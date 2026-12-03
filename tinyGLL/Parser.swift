//
//  Parser.swift
//  tinyGLL
//
//  Created by Johannes Brands on 2026.08.28.
//

import Foundation

// tinyGLL parses 'input' according to 'syntax' in a CNP - Clustered Nonterminal Parsing style.
// This file is what the two engines share: the grammar, its reader, descriptors and yields.
// The engines themselves, each a subclass of Parser:
//   CNP.swift        plain CNP: every call gets a cluster
//   LazyCNP.swift    lazy CNP: a cluster is made only when it can be shared (LazyCNP.md)

// "Derivation representation using binary subtree sets"
// https://pure.royalholloway.ac.uk/ws/portalfiles/portal/33174042/Accepted_Manuscript.pdf

// "A Reference GLL Implementation"
// https://pure.royalholloway.ac.uk/ws/portalfiles/portal/56267014/sle23RefGLL.pdf

// Naming, as in the papers. The same letter means different things in a descriptor
// and in a yield, so the two conventions are spelled out once here:
//   L        a grammar slot (a position in a production)
//   X        a nonterminal (its LHS definition node)
//   in a descriptor (L, k, i):     k = cluster index,  i = input index
//   in a BinarySpan (i, k, j):     i = left extent,    k = pivot,  j = right extent
// So a descriptor's 'k' becomes a span's 'i', which is why addYield is called
// as addYield(L: cL, i: cU, k: cI, ...) — the swap is deliberate, not a typo.

// Start symbol 'S'. Empty production 'ε'.
// Terminals/nonterminals are single lowercase/uppercase letters.
// Space and newline are skipped.
// Brackets: ( ) group, [ ] optional, { } zero or more, < > one or more. E.g. S = { a | b c } [ d ] .
// A pick of [ ] and a round of { } or < > must read something (skipping is how they read
// nothing), except the one round of a < > over nothing.

//T = a | b | c | d | e | f | g | h | i | j | k | l | m | n | o | p | q | r | s | t | u | v | w | x | y | z | ε .
//N = A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R | S | T | U | V | W | X | Y | Z .

//S = < P > .
//P = N '=' A '.' .
//A = Q | Q '|' A .
//Q = F | F Q .
//F = T | N .


nonisolated enum GrammarError: Error, CustomStringConvertible {
    case unexpectedCharacter(Character, at: Int)
    case unexpectedFactor(Character, at: Int)
    case missingStartSymbol

    var description: String {
        switch self {
        case .unexpectedCharacter(let c, let position):
            return "found an unexpected '\(c)' at position \(position)"
        case .unexpectedFactor(let c, let position):
            return "found an unexpected factor '\(c)' at position \(position)"
        case .missingStartSymbol:
            return "missing start symbol 'S'"
        }
    }
}

// 'GrammarNode' builds a binary tree with its 'seq' and 'alt' links.
// terminal, nonTerminal and epsilon nodes are stored as T, N, EPS.
// The ALT and END nodes signal the start and end of a sequence.
// A bracket DO ( ), OPT [ ], KLN { }, POS < > is a nonterminal defined in place: its 'alt'
// leads to its body, an unnamed definition "(" whose alternates are the bracket's. The engines
// never see a bracket: the factored copy (Factor.swift) makes it calls of its body and FORKs.
// FORK and DONE occur only in that copy.
nonisolated enum GrammarNodeKind {
    case T, N, EPS, ALT, END, DO, OPT, KLN, POS, FORK, DONE

    var isBracket: Bool { self == .DO || self == .OPT || self == .KLN || self == .POS }
}

/// What a caller needs from what it calls. Kept on the return edge, so callers with
/// different needs still share one cluster.
nonisolated enum Need: Hashable {
    case anything       // may read anything, including nothing
    case something      // must read something
    case nothing        // must read nothing: the one empty round of a < > over nothing

    /// Whether a result spanning [start, end) satisfies this occurrence.
    func accepts(start: Int, end: Int) -> Bool {
        switch self {
        case .anything:  true
        case .something: end > start
        case .nothing:   end == start
        }
    }

    /// Whether prediction may seed alternatives that proceed without consuming input.
    var acceptsEmpty: Bool { self != .something }
}

nonisolated final class GrammarNode {
    let kind: GrammarNodeKind
    let name: Character

    var alt, seq: GrammarNode?

    var need = Need.anything          // a call: what its caller needs from it

    let number: Int // unique number to identify the node

    var origins: [GrammarNode] = [] {   // in the factored copy: the nodes as written it stands for
        didSet {
            originNumbers = origins.map(\.number)
            onlyOrigin = origins.count == 1 ? origins[0].number : -1
        }
    }
    // The same as numbers, which addYield reads without retaining nodes; the one, if there is one.
    private(set) var originNumbers: [Int] = []
    private(set) var onlyOrigin = -1

    // A hidden call with ports (Factor.swift): per port where the caller goes on, and the nodes as
    // written a return there yields on. On an END: the port it returns at.
    var ports: [GrammarNode] = []
    var portOrigins: [[GrammarNode]] = []
    var port = 0

    /// Where the caller goes on after this call returned at `port`.
    func next(after port: Int) -> GrammarNode { ports.isEmpty ? seq! : ports[port] }

    /// The nodes as written a return at `port` yields on.
    func returnOrigins(_ port: Int) -> [GrammarNode] { ports.isEmpty ? origins : portOrigins[port] }

    // Filled by computeFirstAndFollow() (Prediction.swift), as in ApusApus:
    var first: Set<Character> = []      // a slot: FIRST of the rest of its alternate, ε if that can read nothing
                                        // a definition: FIRST of the definition
    var follow: Set<Character> = []     // a slot: what can come right after this node
                                        // a definition: FOLLOW of the definition

    init(_ kind: GrammarNodeKind, _ name: Character, number: Int) {
        self.kind = kind
        self.name = name
        self.number = number
    }
}

// Paper: descriptor = (L, k, i) — grammar slot, cluster index, input index. The cluster is held
// as the object itself, so a return reaches its return edges without looking the cluster up.
nonisolated struct Descriptor: Hashable {
    let L: GrammarNode          // grammar slot
    let cluster: ParseCluster   // the cluster (X, k): k is where the containing nonterminal was entered
    let i: Int                  // input index: how far this attempt has got
}

// The (ambiguous) parse tree is stored as a set of binary spans a.k.a. Binary Subtree Representation, not in an SPPF.
nonisolated struct BinarySpan: Hashable {
    //   (i:k:k)   an epsilon yield          — pivot at the right extent
    //   (i:k:k+1) a terminal yield          — one character consumed
    //   (i:k:j)   a prefix + postfix yield  — prefix [i,k), postfix [k,j)
    //   (i:i:j)   a nonterminal yield       — pivot at the left extent
    let i:  Int
    let k: Int
    let j: Int
}

// Paper: crfNode (L, i) — a grammar slot paired with an input position
// "At this slot in the grammar and at this index in the input".
// Used in two roles, and 'index' means something different in each:
//   as a cluster key   (slot: the LHS nonterminal, index: cI) — where the cluster starts
//   as a return node   (slot: the RHS nonterminal, index: cU) — where the caller started (the
//                      stack diagram only; the engine keeps return edges as ReturnEdge)
nonisolated struct ParsePosition: Hashable {
    let slot: GrammarNode
    let index: Int
    var need: Need = .anything    // return nodes only
}

/// The identity of a shared call: definition X entered at input position k.
/// Kept separate from ParsePosition, whose `need` belongs only to diagram return nodes.
nonisolated struct ClusterKey: Hashable {
    let definition: GrammarNode
    let start: Int
}

/// Viable alternate slots, optimized for the common deterministic case without allocating an Array.
nonisolated struct FittingAlternates {
    private(set) var first: GrammarNode?
    private(set) var remainder: [GrammarNode]?

    mutating func append(_ slot: GrammarNode) {
        if first == nil {
            first = slot
        } else if remainder == nil {
            remainder = [slot]
        } else {
            remainder?.append(slot)
        }
    }
}

/// A cluster is briefly unregistered while being built, private while exactly one path owns it,
/// and registered once another path may need to find or share it.
nonisolated enum ClusterState {
    case unregistered
    case privatePath(ReturnEdge)
    case registered
}

// Paper: clusterNode (X, k), the call of X at k: one node of the call stack, shared by all its
// callers once it is in the crf dictionary.
nonisolated final class ParseCluster: Hashable {
    let definition: GrammarNode     // X
    let start: Int                  // k
    var returns: Set<ReturnEdge> = []
    var pops: Set<Pop> = []         // Paper: P — contingent returns
    var seededEmptyAlternatives: Bool
    var state = ClusterState.unregistered

    init(_ definition: GrammarNode, at start: Int, seeded: Need) {
        self.definition = definition
        self.start = start
        self.seededEmptyAlternatives = seeded.acceptsEmpty
    }

    var isRegistered: Bool {
        if case .registered = state { return true }
        return false
    }

    static func == (lhs: ParseCluster, rhs: ParseCluster) -> Bool { lhs === rhs }
    func hash(into hasher: inout Hasher) { hasher.combine(ObjectIdentifier(self)) }
}

// A contingent return: where the call ended, and at which port (0 but for a hidden call with ports).
nonisolated struct Pop: Hashable {
    let end: Int
    let port: Int
}

// A return edge: the occurrence (a nonterminal or a bracket) that called, the caller's cluster,
// and what the caller needs from the call.
nonisolated struct ReturnEdge: Hashable {
    let slot: GrammarNode
    let caller: ParseCluster
    let need: Need

    var index: Int { caller.start }     // where the caller started
}

// MARK: - Parser

nonisolated class Parser {

    var syntax: [Character]
    var input: [Character]

    // stores LHS nonTerminal definition grammar trees by name.
    var nonTerminalDefinitions: [Character: GrammarNode] = [:]

    // the bodies of the brackets, unnamed definitions
    var bracketDefinitions: [GrammarNode] = []

    var allDefinitions: [GrammarNode] {
        nonTerminalDefinitions.values.sorted { $0.number < $1.number } + bracketDefinitions
    }

    // The factored copy the engines run on (Factor.swift): its definitions, and its start.
    var factoredDefinitions: [GrammarNode] = []
    private(set) var parseRoot: GrammarNode?

    /// Numbers handed out to GrammarNodes so far, and so also the size 'yields' needs.
    private(set) var nodeCount = 0

    var unique: Set<Descriptor> = []
    var remaining: [Descriptor] = []

    // The three parse registers, all set by getDescriptor().
    var cL: GrammarNode!            // current grammar slot (seeded by the first getDescriptor())
    var cC: ParseCluster!           // current cluster
    var cI = 0                      // current input index

    var cU: Int { cC.start }        // current cluster index: input position where the nonterminal was entered

    // Individual 'GrammarNode' yields are retrievable by GrammarNode.number index.
    var yields: [Set<BinarySpan>] = []

    // Paper: CRF - Call Return Forest
    var crf: [ClusterKey: ParseCluster] = [:]

    init(syntax: String, input: String) {
        self.syntax = Array(syntax)
        self.input = Array(input)
    }

    /// The character at `j`; '$' past the end of the input.
    func character(at j: Int) -> Character {
        j < input.count ? input[j] : endOfInput
    }

    /// The only way a GrammarNode should be made: it is the numbering that keeps 'yields'
    /// indexable by `node.number`.
    func makeNode(_ kind: GrammarNodeKind, _ name: Character) -> GrammarNode {
        defer { nodeCount += 1 }
        return GrammarNode(kind, name, number: nodeCount)
    }

    // MARK: Parse the grammar

    // Recursive descent parser to transform the 'syntax' string into a 'grammarNode' tree.
    func parseGrammar() throws {
        var i = 0
        var c: Character = "$"

        // 'c' is the current unconsumed character, 'i' is the index after 'c'.
        func next(expect predicate: (Character) -> Bool = { _ in true } ) throws {
            if !predicate(c) {
                throw GrammarError.unexpectedCharacter(c, at: i - 1)
            }
            while i < syntax.count && ( syntax[i] == " " || syntax[i] == "\n" ) {
                i += 1
            }
            if i < syntax.count {
                c = syntax[i]
                i += 1
            } else {
                c = "$"
            }
        }

        var nonTerminalReferences: [GrammarNode] = []   // RHS nonTerminal (forward/backward) references

        func production() throws {
            let name = c
            try next() { $0.isUppercase }
            // A nonterminal defined again gets its new alternates after the old ones, as in ApusApus.
            let definition = nonTerminalDefinitions[name] ?? makeNode(.N, name)
            nonTerminalDefinitions[name] = definition
            try next() { $0 == "=" }
            let added = try alternates(of: definition)
            if var last = definition.alt {
                while let alternate = last.alt { last = alternate }
                last.alt = added
            } else {
                definition.alt = added
            }
            try next() { $0 == "." }
        }

        // 'owner' is the definition the alternates belong to: a production's LHS, or the body
        // of a bracket. Every END links back to it.
        func alternates(of owner: GrammarNode) throws -> GrammarNode {
            let startOfAlternates = try sequence(of: owner)
            var tmp = startOfAlternates
            while c == "|" {
                try next()
                let nextAlternate = try sequence(of: owner)
                tmp.alt = nextAlternate
                tmp = nextAlternate
            }
            return startOfAlternates
        }

        func sequence(of owner: GrammarNode) throws -> GrammarNode {
            let startOfSequence = makeNode(.ALT, "[")
            var tmp = startOfSequence
            repeat {
                let symbol = try factor()
                tmp.seq = symbol
                tmp = symbol
            } while c.isLetter || "([{<".contains(c)

            let end = makeNode(.END, "]")
            tmp.seq = end
            end.seq = owner
            end.alt = startOfSequence
            return startOfSequence
        }

        // The body of a bracket: an unnamed definition holding the bracket's alternates.
        func body() throws -> GrammarNode {
            let body = makeNode(.N, "(")
            bracketDefinitions.append(body)
            body.alt = try alternates(of: body)
            return body
        }

        func factor() throws -> GrammarNode {
            switch c {
            case "(":
                let bracket = makeNode(.DO, c)
                try next()
                bracket.alt = try body()
                try next() { $0 == ")" }
                return bracket
            case "[":
                let bracket = makeNode(.OPT, c)
                try next()
                bracket.alt = try body()
                try next() { $0 == "]" }
                return bracket
            case "{":
                let bracket = makeNode(.KLN, c)
                try next()
                bracket.alt = try body()
                try next() { $0 == "}" }
                return bracket
            case "<":
                let bracket = makeNode(.POS, c)
                try next()
                bracket.alt = try body()
                try next() { $0 == ">" }
                return bracket
            default:
                break
            }
            let symbol: GrammarNode
            if c == "ε" {
                symbol = makeNode(.EPS, c)
            } else if c.isUppercase {
                symbol = makeNode(.N, c)
                nonTerminalReferences.append(symbol)
            } else if c.isLowercase {
                symbol = makeNode(.T, c)
            } else {
                throw GrammarError.unexpectedFactor(c, at: i - 1)
            }
            try next()
            return symbol
        }

        try next()
        while c != "$" {
            try production()
        }

        // resolve RHS references to nonTerminals
        for ref in nonTerminalReferences {
            ref.alt = nonTerminalDefinitions[ref.name]
        }
    }

    // MARK: Descriptors

    // Paper: dscAdd(L, k, i)
    func addDescriptor(L: GrammarNode, cluster: ParseCluster, i: Int) {
        let d = Descriptor(L: L, cluster: cluster, i: i)
        if unique.insert(d).inserted {
            remaining.append(d)
        }
    }

    // The current path goes on in place at (L, cluster, i): true unless another path took it before.
    func claim(L: GrammarNode, cluster: ParseCluster, i: Int) -> Bool {
        unique.insert(Descriptor(L: L, cluster: cluster, i: i)).inserted
    }

    // Paper: ntAdd(X, j) — add descriptors for the alternates the next character predicts.
    // A caller that needs something only gets the alternates that can begin with it.
    func addDescriptorsForAlternates(of cluster: ParseCluster, need: Need) {
        let alternatives = fittingAlternates(of: cluster.definition, at: cluster.start, need: need)
        if let slot = alternatives.first {
            addDescriptor(L: slot, cluster: cluster, i: cluster.start)
        }
        if let remainder = alternatives.remainder {
            for slot in remainder {
                addDescriptor(L: slot, cluster: cluster, i: cluster.start)
            }
        }
    }

    // Enter a cluster in the crf dictionary, so later callers of (X, k) find and share it.
    func register(_ cluster: ParseCluster) {
        let edge: ReturnEdge?
        switch cluster.state {
        case .unregistered:
            edge = nil
        case .privatePath(let privateEdge):
            edge = privateEdge
        case .registered:
            preconditionFailure("cluster registered twice")
        }
        crf[ClusterKey(definition: cluster.definition, start: cluster.start)] = cluster
        cluster.state = .registered
        if let edge {
            cluster.returns.insert(edge)
        }
    }

    // The first slots of the alternates of X that can go on at j, for a caller with `need`.
    func fittingAlternates(of X: GrammarNode, at j: Int, need: Need) -> FittingAlternates {
        var slots = FittingAlternates()
        var alt = X.alt
        while let node = alt {
            let slot = node.seq!
            if viable(slot, at: j, acceptsNothing: need.acceptsEmpty) {
                slots.append(slot)
            }
            alt = node.alt
        }
        return slots
    }

    func getDescriptor() -> Bool {
        guard let d = remaining.popLast() else { return false }
        cL = d.L
        cC = d.cluster
        cI = d.i
        return true
    }

    // Paper: bsrAdd(X = α·β, i, k, j) — i/k/j are the left extent, pivot and right extent.
    // `L` is a node of the factored copy: the yield goes to each node as written it stands for.
    func addYield(L: GrammarNode, i: Int, k: Int, j: Int) {
        let bs = BinarySpan(i: i, k: k, j: j)
        if L.onlyOrigin >= 0 {
            yields[L.onlyOrigin].insert(bs)
            return
        }
        for number in L.originNumbers {
            yields[number].insert(bs)
        }
    }

    func addYield(to origins: [GrammarNode], i: Int, k: Int, j: Int) {
        let bs = BinarySpan(i: i, k: k, j: j)
        for origin in origins {
            yields[origin.number].insert(bs)
        }
    }

    // The end of an inlined occurrence (Factor.swift): the yields its call would have written,
    // the completion of its definition and the occurrence itself, both from cU, where it started.
    func addDoneYields(_ done: GrammarNode) {
        let bs = BinarySpan(i: cU, k: cU, j: cI)
        for occurrence in done.origins {
            yields[occurrence.alt!.number].insert(bs)
            yields[occurrence.number].insert(bs)
        }
    }

    // MARK: Parse the input

    func parseInput() throws {
        try prepareInputGrammar()
        try parsePreparedInput()
    }

    /// Factors the grammar and computes prediction sets. Benchmarks call this before starting
    /// the clock so interpreted and generated LazyCNP both time descriptor processing only.
    func prepareInputGrammar() throws {
        guard let written = nonTerminalDefinitions["S"] else {
            throw GrammarError.missingStartSymbol
        }
        let grammarRoot = factor(written)
        parseRoot = grammarRoot
        computeFirstAndFollow(start: grammarRoot)
    }

    /// Parses using a grammar prepared by `prepareInputGrammar()`. The parser must be fresh:
    /// descriptor, cluster and yield state are accumulated rather than reset here.
    func parsePreparedInput() throws {
        guard let grammarRoot = parseRoot else {
            throw GrammarError.missingStartSymbol
        }
        let root = ParseCluster(grammarRoot, at: 0, seeded: .anything)
        register(root)
        addDescriptorsForAlternates(of: root, need: .anything)

        // make the yield storage large enough
        yields = Array(repeating: [], count: nodeCount)

        parseDescriptors()
    }

    // MARK: The engine

    // What a call and a return do is the engine's: CNP.swift, LazyCNP.swift. `enter` and `leave` are
    // true when the current path goes on in place, inside the call or after the return.
    //
    // Paper: call(L, i, j) — enter a nonterminal (BSR paper §5.3.1, where "L is Y = αX·β":
    // the slot with the dot AFTER the called nonterminal). The paper labels both the CRF node
    // and the BSR element with that slot.
    //
    // The return edge here stores the occurrence itself — the call node, the dot BEFORE — because
    // one stored node then serves both uses on the way back out (see resume):
    //   edge.slot        is the yield key      (paper: bsrAdd(L, ...))
    //   edge.slot.seq!   is the paper's L      (paper: dscAdd(L, ...))
    // Storing the paper's L instead would require a backward link to recover the nonterminal
    // for the yield. node ↔ node.seq is a bijection, so this is a relabeling, not a difference.
    //
    // `occurrence` (a call node of the factored copy) is called at `j` from the cluster `caller`.
    func enter(_ occurrence: GrammarNode, from caller: ParseCluster, at j: Int, need: Need) -> Bool {
        fatalError("\(#function): use an engine, CNP or LazyCNP")
    }

    func leave(port: Int) -> Bool {
        fatalError("\(#function): use an engine, CNP or LazyCNP")
    }

    /// A new path starts, at a descriptor.
    func startPath() {}

    /// A FORK sends a branch on by descriptor, in the current cluster.
    func willSplit() {}

    // One return: the call on `edge`, made at `start`, has read up to `end`, and returned at `port`.
    func resume(_ edge: ReturnEdge, start: Int, end: Int, port: Int = 0) {
        guard edge.need.accepts(start: start, end: end) else { return }
        let occurrence = edge.slot
        addYield(to: occurrence.returnOrigins(port), i: edge.index, k: start, j: end)
        addDescriptor(L: occurrence.next(after: port), cluster: edge.caller, i: end)
    }

    func parseDescriptors() {
        nextDescriptor: while getDescriptor() {
            startPath()
            while true {
                switch cL.kind {
                case .T:
                    // Past the end of input there is nothing to match
                    if cI < input.count && input[cI] == cL.name {
                        addYield(L: cL, i: cU, k: cI, j: cI+1)
                        cI += 1
                        cL = cL.seq!
                    } else {
                        continue nextDescriptor
                    }
                case .N:
                    // A call, with what its caller needs from it.
                    guard viable(cL, at: cI), enter(cL, from: cC, at: cI, need: cL.need) else {
                        continue nextDescriptor
                    }
                case .EPS:
                    addYield(L: cL, i: cU, k: cI, j: cI)
                    cL = cL.seq!
                case .FORK:
                    // Where alternates that begin alike part, or a bracket chooses (Factor.swift): on in place
                    // with the first branch that fits; any other one is a split: a descriptor for it,
                    // in this cluster.
                    var next: GrammarNode?
                    var split = false
                    var alt = cL.alt
                    while let a = alt {
                        if viable(a.seq!, at: cI) {
                            if next == nil { next = a.seq! } else {
                                if !split { willSplit() }
                                addDescriptor(L: a.seq!, cluster: cC, i: cI)
                                split = true
                            }
                        }
                        alt = a.alt
                    }
                    guard let next, !split || claim(L: next, cluster: cC, i: cI) else { continue nextDescriptor }
                    cL = next
                    if next.kind == .N {    // tested above: enter without testing again
                        guard enter(next, from: cC, at: cI, need: next.need) else { continue nextDescriptor }
                    }
                case .DONE:
                    addDoneYields(cL)
                    cL = cL.seq!
                case .ALT, .DO, .OPT, .KLN, .POS:
                    fatalError(#function + ": not in the factored copy")
                case .END:
                    addYield(L: cL, i: cU, k: cU, j: cI)     // an END stands for its definition
                    guard leave(port: cL.port) else { continue nextDescriptor }
                }
            }
        }
    }

    /// True when the start symbol yields a span covering the whole input.
    var parseAccepted: Bool {
        guard let root = nonTerminalDefinitions["S"], yields.indices.contains(root.number) else {
            return false
        }
        return yields[root.number].contains { $0.i == 0 && $0.j == input.count }
    }

    /// Reads the grammar and then the input in one go, which is what every caller wants.
    /// Grammar errors surface before the input is looked at, so a caller that wants to draw
    /// the grammar of a rejected input can still do so from `nonTerminalDefinitions`.
    func run() throws {
        try parseGrammar()
        try parseInput()
    }
}
