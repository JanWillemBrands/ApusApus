//
//  Grammar.swift
//  ApusApus
//
//  Created by Johannes Brands on 2026.03.13.
//

import OSLog

// Internal sentinel strings for FIRST/FOLLOW sets and the symbol table:
//   end-of-input:  "○" (WHITE CIRCLE U+25CB)
//   epsilon:       ""  (empty string), displayed as "ε"


// Result of parsing an APUS grammar file.
// Holds all grammar artifacts needed by downstream consumers.
class Grammar {
    var startSymbol: String = ""
    var terminals: [String: TokenPattern] = [:]
    var nonTerminals: [String: GrammarNode] = [:]
    var messages: [String] = []
    var preamble: [String] = []
    var epilogue: [String] = []
    var flavorNameToBit: [String: UInt64] = [:]
    /// Flavor copies `X⟨m⟩` made by `specializeFlavors()`; `nonTerminals` keeps only
    /// the originals, so by-name lookups see `X⟨0⟩`. See `instances(of:)` / `allProductions`.
    var specializations: [GrammarNode] = []
    var specializationsByName: [String: [GrammarNode]] = [:]
    /// Notices from `specializeFlavors()`: per-flavor copy counts, scope exits, annotations with
    /// no effect. Also logged; kept here so tests and tools can inspect them.
    var flavorReport: [String] = []

    var root: GrammarNode = GrammarNode(kind: .EOS, name: "○")
    var isLL1: Bool = true
    /// Number of grammar nodes numbered during `resolveGrammarNodeLinks`; node
    /// numbers are compact per grammar ([0, nodeCount)). Used to size per-parse
    /// arrays (e.g. `MessageParser.yields`) to this grammar rather than a global.
    var nodeCount: Int = 0
    /// True when unquoted synthetic layout terminals (>>| / |<<) are used in productions.
    var usesInjectedLayoutTokens: Bool = false

    func flavorBit(named name: String) throws -> UInt64 {
        if let bit = flavorNameToBit[name] { return bit }
        guard flavorNameToBit.count < UInt64.bitWidth else {
            throw ApusParserError.unexpectedToken(explanation: "too many flavors; APUS supports at most 64")
        }
        let bit = UInt64(1) << UInt64(flavorNameToBit.count)
        flavorNameToBit[name] = bit
        return bit
    }
    
    // MARK: - Integer Symbol Table
    //
    // The parsing hot path (viable, tokenMatch) originally compared strings:
    //   slot.first.contains(token.kind)    — hashes a String, probes a Set<String>
    //   cL.name == token.kind              — compares two Strings
    //
    // To eliminate string hashing/comparison overhead, we assign each terminal
    // a sequential integer ID following the ART numbering convention:
    //   0        = EOS ($)
    //   1..T     = terminals (assigned during grammar construction)
    //   T+1      = epsilon (ε) — a sentinel in first sets signalling nullability
    //
    // GrammarNode.nameID mirrors terminal-like node names. FIRST, FOLLOW and the other sets of
    // terminals are `TerminalSet`s of these IDs, computed on IDs from the start; names are only for
    // the grammar text and for printing (`names(of:)`).

    // the representation of the BNF empty production are:
    // in apus grammar specifications: the empty string "" or the epsilon character 'ε'
    // in canonical ebnf() or ebnfDot() output: 'ε' GREEK SMALL LETTER EPSILON U+03B5
    // internally in FIRST and FOLLOW sets: `TerminalSet.hasEpsilon`

    // the representation of the end-of-input token: "○" (BLACK CIRCLE U+25CF), displayed as "$"

    /// Maps terminal name → integer ID. Initialised with "○" → 0 (EOS).
    var symbolToID: [String: Int] = ["○": 0]

    /// The integer ID of the epsilon sentinel (the `nameID` of `.EPS` nodes; in a `TerminalSet`, ε
    /// is `hasEpsilon`). Set by `finalizeSymbolTable()` after all terminals are registered.
    var epsilonID: Int!

    /// The integer ID for the end-of-string sentinel "○" token.
    /// Pre-seeded at Grammar init with ID 0 (see `symbolToID` default value).
    var eosID: Int { 0 }
    
    /// Register a terminal kind and return its integer ID. Idempotent.
    /// Called from `regex()` and `literal()` during grammar construction.
    @discardableResult
    func registerTerminal(_ name: String) -> Int {
        if let existing = symbolToID[name] { return existing }
        let id = symbolToID.count
        symbolToID[name] = id
        return id
    }
    
    /// Assign epsilon its ID (T+1). Call after all terminals are registered
    /// but before `assignNameIDs()`.
    func finalizeSymbolTable() {
        epsilonID = symbolToID.count
        symbolToID[""] = epsilonID
        symbolNames = Array(repeating: "", count: symbolToID.count)
        for (name, id) in symbolToID { symbolNames[id] = name }
    }

    /// Name of each symbol ID (`finalizeSymbolTable`).
    private(set) var symbolNames: [String] = []

    /// The names of a set's terminals, and "" for ε: for printing and diagnostics.
    func names(of set: TerminalSet) -> Set<String> {
        var result = Set(set.map { symbolNames[$0] })
        if set.hasEpsilon { result.insert("") }
        return result
    }
    
    /// Walk all grammar nodes and set `nameID` on terminal-like nodes
    /// (.T, .TI, .C, .B, .EOS, .EPS) by looking up their `str` in `symbolToID`.
    /// Nonterminal nodes keep the default `nameID = -1` since they are never
    /// compared against tokens — only terminal nodes need to match token kinds.
    func assignNameIDs() {
        root.nameID = symbolToID["○"]!
        for node in allProductions {
            assignNameIDsRecursive(node)
        }
    }

    private func assignNameIDsRecursive(_ node: GrammarNode) {
        switch node.kind {
        case .EOS:
            node.nameID = symbolToID["○"]!
        case .T, .TI, .C, .B:
            node.nameID = symbolToID[node.name]!
            // The `---( … )` annotation by ID; a name that is no terminal excludes nothing.
            node.exclude = TerminalSet()
            for name in node.excludeNames { if let id = symbolToID[name] { node.exclude.insert(id) } }
        case .EPS:
            node.nameID = epsilonID
        default:
            break
        }
        // Follow seq/alt links, avoiding cycles:
        // - END.seq points back to its bracket
        // - RHS nonterminal .alt points to the LHS definition (would cause infinite loop)
        // LHS nonterminals (seq == nil) must follow .alt to reach their production alternates.
        if node.kind != .END {
            if let seq = node.seq { assignNameIDsRecursive(seq) }
        }
        if node.kind == .N {
            if node.seq == nil, let alt = node.alt { assignNameIDsRecursive(alt) }
        } else if node.kind != .END {
            if let alt = node.alt { assignNameIDsRecursive(alt) }
        }
    }

    // MARK: - Exclusion Set Propagation
    //
    // The `---` annotation in APUS grammar files declares that certain keywords
    // should never be treated as a specific terminal in that context:
    //
    //   identifier = plainIdentifier ---("if" "let" "var" ...) | escapedIdentifier .
    //
    // This means: when the head token is "if", don't try the plainIdentifier dual
    // for this grammar node. The annotation seeds an `exclude` set on the terminal.
    //
    // Propagation: the exclude set is propagated upward through the grammar so that
    // parent nonterminals can reject Schrödinger duals early in `viable`,
    // before creating descriptors that would fail deep inside the grammar.
    //
    // The propagation rules are:
    //   - Terminal with `---`:    seed (already set by ApusParser)
    //   - RHS nonterminal N(X):  inherit from LHS definition of X
    //   - LHS nonterminal:       intersection over alternates that contribute the terminal
    //   - ALT:                   inherit from the first seq-chain symbol that contributes
    //   - Bracket (DO/OPT/KLN/POS): intersection over alternates
    //   - Sequence with nullable prefix: skip nullable nodes whose own content doesn't
    //     contribute, continue to the next symbol in the chain
    //
    // Intersection semantics ensure that if ANY path to the terminal lacks an
    // exclusion, the parent conservatively allows the dual (no false rejections).
    // Alternates with empty exclude (not yet resolved) are skipped to let the
    // fixpoint converge for self-referencing rules.
    //
    // The exclude sets are independent of FIRST/FOLLOW — they are computed in a
    // separate pass after FIRST/FOLLOW have converged, and stored in `exclude` on each GrammarNode.
    //
    // At parse time, `viable` and `tokenMatch` apply these via per-end
    // LCNP checks: if an excluded terminal matches the same end as a candidate,
    // suppress that candidate.

    /// Entry point: propagate `exclude` sets from seed terminals upward through the grammar.
    /// Call after FIRST/FOLLOW have converged and before `populatePrediction`.
    ///
    /// The exclude at a node is an INTERSECTION over the alternates/paths that can
    /// reach an excluded terminal (a token is suppressed only if EVERY reading
    /// excludes it — if any path allows it, the parent must allow it). Intersection
    /// is NON-monotonic (more information shrinks the set), so this MUST be computed
    /// as a GREATEST fixpoint: every non-terminal node starts at TOP (the universe of
    /// excluded terminals) and shrinks via intersection until stable, with a
    /// genuinely-empty contributing alternate forcing ∅. Terminals are pinned to
    /// their `---` seed.
    ///
    /// An earlier version accumulated with `formUnion` (a LEAST fixpoint) and
    /// skipped alternates whose exclude was still empty — conflating "unresolved"
    /// with "resolved to ∅". That made the result depend on the order in which
    /// `nonTerminals` (a Dictionary) was iterated: whichever alternate resolved
    /// first was unioned in and could never shrink. With a shared/cached grammar
    /// that non-confluence surfaced as a per-process (hash-seeded) parse flake
    /// (e.g. `for:` argument labels intermittently rejected). The greatest fixpoint
    /// is order-independent by construction.
    func propagateExcludeSets() {
        var universe = TerminalSet()
        for nt in allProductions {
            collectExcludedTerminals(nt, into: &universe)
        }
        guard !universe.isEmpty else { return }

        // Deterministic enumeration of every reachable node (for the fixpoint sweep).
        var allNodes: [GrammarNode] = []
        var seen: Set<ObjectIdentifier> = []
        func gather(_ n: GrammarNode) {
            guard seen.insert(ObjectIdentifier(n)).inserted else { return }
            allNodes.append(n)
            walkChildren(n) { gather($0) }
        }
        for (_, nt) in nonTerminals.sorted(by: { $0.key < $1.key }) { gather(nt) }
        for nt in specializations { gather(nt) }

        // Computed exclude for non-terminal nodes; terminals read their `---` seed.
        // Unresolved non-terminals default to TOP (`universe`) — the greatest-fixpoint
        // start point — so an as-yet-uncomputed alternate contributes nothing to an
        // intersection (∩ universe = no-op) rather than a spurious ∅.
        var exc: [ObjectIdentifier: TerminalSet] = [:]
        func cur(_ n: GrammarNode) -> TerminalSet {
            if n.kind.isTerminal { return n.exclude }
            return exc[ObjectIdentifier(n)] ?? universe
        }

        func intersectAlts(_ node: GrammarNode) -> TerminalSet {
            var result: TerminalSet? = nil
            var alt = node.alt
            while let a = alt {
                if !a.first.isDisjoint(with: universe) {   // this alternate can reach an excluded terminal
                    let e = cur(a)
                    result = (result == nil) ? e : result!.intersection(e)
                }
                alt = a.alt
            }
            return result ?? []
        }

        func seqChainExc(_ start: GrammarNode?) -> TerminalSet {
            var node = start
            while let n = node {
                if n.kind == .END { break }
                if ownFirstContains(n, excludedTerminals: universe) {
                    if n.isNullable {
                        let cont = seqChainExc(n.seq)
                        let own = cur(n)
                        return cont.isEmpty ? own : own.intersection(cont)
                    }
                    return cur(n)
                }
                guard n.isNullable else { break }
                node = n.seq
            }
            return []
        }

        func recompute(_ node: GrammarNode) -> TerminalSet {
            // Only nodes whose FIRST can reach an excluded terminal participate.
            if node.first.isDisjoint(with: universe) { return [] }
            switch node.kind {
            case .N where node.seq != nil:            // RHS nonterminal → inherit its LHS
                return node.alt.map(cur) ?? []
            case .N:                                   // LHS nonterminal → ∩ over alternates
                return intersectAlts(node)
            case .ALT:                                 // alternate → first contributing seq element
                return seqChainExc(node.seq)
            case .DO, .OPT, .KLN, .POS:                // bracket → ∩ over alternates
                return intersectAlts(node)
            default:
                return []
            }
        }

        // Greatest fixpoint: values start at TOP and only shrink, so this terminates.
        var changed = true
        while changed {
            changed = false
            for n in allNodes where !n.kind.isTerminal {
                let newExc = recompute(n)
                if cur(n) != newExc {
                    exc[ObjectIdentifier(n)] = newExc
                    changed = true
                }
            }
        }

        // Publish computed excludes onto the nodes (terminals keep their seed).
        for n in allNodes where !n.kind.isTerminal {
            n.exclude = exc[ObjectIdentifier(n)] ?? []
        }
    }

    private func collectExcludedTerminals(_ node: GrammarNode, into result: inout TerminalSet) {
        if !node.exclude.isEmpty && node.kind.isTerminal {
            result.insert(node.nameID)
        }
        walkChildren(node) { collectExcludedTerminals($0, into: &result) }
    }

    /// Does this node's OWN content (not continuation) contribute an excluded terminal to FIRST?
    private func ownFirstContains(_ node: GrammarNode, excludedTerminals: TerminalSet) -> Bool {
        switch node.kind {
        case .T, .TI, .C, .B:
            return excludedTerminals.contains(node.nameID)
        case .N:
            guard let lhs = node.alt else { return false }
            return !lhs.first.isDisjoint(with: excludedTerminals)
        case .DO, .OPT, .KLN, .POS:
            var alt = node.alt
            while let a = alt {
                if !a.first.isDisjoint(with: excludedTerminals) { return true }
                alt = a.alt
            }
            return false
        default:
            return false
        }
    }

    // MARK: - Grammar Graph Traversal Helpers

    /// Visit children of a grammar node (seq and alt links), avoiding cycles.
    private func walkChildren(_ node: GrammarNode, _ visit: (GrammarNode) -> Void) {
        if node.kind != .END, let seq = node.seq { visit(seq) }
        if node.kind == .N {
            if node.seq == nil, let alt = node.alt { visit(alt) }
        } else if node.kind != .END {
            if let alt = node.alt { visit(alt) }
        }
    }

    /// Load-time data for prediction, once FIRST/FOLLOW and the exclusions are final: per node the
    /// terminals of FIRST predicted without their leading trivia (`firstSlow`), and the kinds of a
    /// token lookaround by ID (`boundaryKinds`).
    func populatePrediction() throws {
        var seen = Set<ObjectIdentifier>()
        func visit(_ node: GrammarNode) throws {
            guard seen.insert(ObjectIdentifier(node)).inserted else { return }
            node.firstSlow = TerminalSet()
            for id in node.first where node.suppressesLeadingTriviaForPrediction(terminalID: id) {
                node.firstSlow.insert(id)
            }
            node.boundaryKinds = TerminalSet()
            switch node.boundaryPredicate {
            case .tokenLookahead(_, let kinds)?, .tokenLookbehind(_, let kinds, _)?:
                for name in kinds {
                    guard let id = symbolToID[name] else {
                        throw GrammarNodeError.undefinedNonTerminal(name: name, definedAsTerminal: false)
                    }
                    node.boundaryKinds.insert(id)
                }
            case nil:
                break
            }
            var failure: Error?
            walkChildren(node) { child in
                guard failure == nil else { return }
                do { try visit(child) } catch { failure = error }
            }
            if let failure { throw failure }
        }
        for node in allProductions { try visit(node) }
    }
}

extension Grammar {
    func populateFirstFollowSets(for node: GrammarNode) throws {
        switch node.kind {
        case .EPS:
            try populateFirstFollowSets(for: node.seq!)
            node.first = node.seq!.first
            updateFollow(for: node)
        case .EOS, .T, .TI, .C:
            try populateFirstFollowSets(for: node.seq!)
            node.first.insert(node.nameID)
            updateFollow(for: node)
        case .B:
            // Boundary/trivia constraints are not part of FIRST/FOLLOW token prediction.
            try populateFirstFollowSets(for: node.seq!)
            node.first = node.seq!.first
            updateFollow(for: node)
        case .N:
            try handleNonTerminal(node)
        case .ALT:
            try populateFirstFollowSets(for: node.seq!)
            node.first = node.seq!.first
            node.follow = node.seq!.follow
        case .DO:
            try handleBracket(node)
        case .OPT:
            node.first.hasEpsilon = true
            try handleBracket(node)
        case .KLN:
            node.first.hasEpsilon = true
            try handleBracket(node)
        case .POS:
            try handleBracket(node)
        case .END:
            node.first = .epsilon
            node.follow = node.seq!.follow
            if node.seq!.kind == .KLN || node.seq!.kind == .POS {
                node.follow.formUnion(node.seq!.first.terminals)
            }
        }
        GrammarNode.sizeofSets += node.first.count + node.follow.count
    }
    
    private func handleNonTerminal(_ node: GrammarNode) throws {
        if let seq = node.seq {
            try populateFirstFollowSets(for: seq)
            updateFollow(for: node)
            // `specializeFlavors()` pre-binds occurrences to their flavor instance.
            if let production = node.alt ?? nonTerminals[node.name] {
                if production.isLexicalToken {
                    let error = """
                    grammar parse error: '\(node.name)' was used as a nonterminal before it was defined as a structured lexical terminal
                    define the terminal before using it in the grammar
                    """
                    Logger.grammar.error("\(error, privacy: .public)")
                    throw GrammarNodeError.undefinedNonTerminal(name: node.name, definedAsTerminal: true)
                }
                node.alt = production
                node.first = production.first
                if node.first.hasEpsilon {
                    node.first.hasEpsilon = false
                    node.first.formUnion(seq.first)
                }
                production.follow.formUnion(node.follow)
            } else {
                var error = "grammar parse error: '\(node.name)' was not defined as a grammar rule\n"
                let definedAsTerminal = terminals[node.name] != nil
                if definedAsTerminal {
                    error += "instead it was defined as terminal \(terminals[node.name]!.source)\n"
                    error += "if this was intended please define the terminal before using it in the grammar"
                    Logger.grammar.error("\(error, privacy: .public)")
                }
                throw GrammarNodeError.undefinedNonTerminal(name: node.name, definedAsTerminal: definedAsTerminal)
            }
        } else {
            try populateFirstFromAlts(node)
        }
    }
    
    private func handleBracket(_ node: GrammarNode) throws {
        try populateFirstFromAlts(node)
        try populateFirstFollowSets(for: node.seq!)
        if node.first.hasEpsilon {
            node.first.hasEpsilon = false
            node.first.formUnion(node.seq!.first)
        }
        updateFollow(for: node)
    }
    
    private func populateFirstFromAlts(_ node: GrammarNode) throws {
        var current = node.alt
        while let altNode = current {
            try populateFirstFollowSets(for: altNode)
            node.first.formUnion(altNode.first)
            current = altNode.alt
        }
    }
    
    private func updateFollow(for node: GrammarNode) {
        node.follow = node.seq!.first
        if node.follow.hasEpsilon {
            node.follow.hasEpsilon = false
            node.follow.formUnion(node.seq!.follow)
        }
    }
}

// MARK: - Parse predicates

extension Grammar {
    /// Load-time preparation for the parser's probes of `>?>(N)`/`>!>(N)` targets, and of the
    /// nonterminals `@left`/`@right` ask about
    /// (documentation/Oracle.md § 4). Runs once FIRST sets have converged:
    ///   - every predicate gets its target (flavored grammars already bound it in `specializeFlavors`);
    ///   - an alternate's first slot probes its predicates' targets (`slotProbes`);
    ///   - a target, and whatever can end one, is `followedByAnything`: N derives a PREFIX of the rest,
    ///     so a probe of N may be followed by any token, and a nullable alternate that ends N must be
    ///     predicted whatever comes next.
    func prepareParsePredicates() {
        var targets: [GrammarNode] = []
        var seen = Set<ObjectIdentifier>()
        func walk(_ node: GrammarNode?) {
            guard let node, seen.insert(ObjectIdentifier(node)).inserted else { return }
            if node.kind == .ALT, !node.forwardPredicates.isEmpty {
                for p in node.forwardPredicates.indices where node.forwardPredicates[p].target == nil {
                    node.forwardPredicates[p].target = nonTerminals[node.forwardPredicates[p].targetName]
                }
                if let first = node.seq, first.kind != .END {
                    first.slotProbes += node.forwardPredicates.compactMap(\.target)
                }
                targets += node.forwardPredicates.compactMap(\.target)
            }
            if node.kind != .END { walk(node.seq) }
            if !node.isRHS { walk(node.alt) }
        }
        for production in allProductions { walk(production) }

        // `@left`/`@right` ask the same kind of question about the edge child: does a listed
        // nonterminal (or, bare, the alternate itself) derive its tokens? The parser probes where
        // that child starts, so the forest holds the answer. A bare `@right` needs no probe: the
        // alternate itself is being parsed from where its first child starts.
        var owners: [GrammarNode] = []
        var seenOwners = Set<ObjectIdentifier>()
        func collectOwners(_ node: GrammarNode?) {
            guard let node, seenOwners.insert(ObjectIdentifier(node)).inserted else { return }
            if node.isLHS || node.kind.isBracket { owners.append(node) }
            if node.kind != .END { collectOwners(node.seq) }
            if !node.isRHS { collectOwners(node.alt) }
        }
        for production in allProductions { collectOwners(production) }
        for owner in owners {
            var alternate = owner.alt
            while let alt = alternate {
                defer { alternate = alt.alt }
                let body = alt.bodySymbols
                guard let first = body.first, let last = body.last else { continue }
                for f in alt.associativityFilters.indices {
                    if alt.associativityFilters[f].targetNodes.isEmpty {
                        alt.associativityFilters[f].targetNodes = alt.associativityFilters[f].targets.compactMap { nonTerminals[$0] }
                    }
                    let filter = alt.associativityFilters[f]
                    let edge = filter.direction == .left ? last : first
                    if filter.targets.isEmpty {
                        if filter.direction == .left { last.slotProbes.append(owner) }
                    } else {
                        edge.slotProbes += filter.targetNodes
                        targets += filter.targetNodes
                    }
                }
            }
        }

        var work: [GrammarNode] = []
        func mark(_ node: GrammarNode) {
            guard !node.followedByAnything else { return }
            node.followedByAnything = true
            work.append(node)
        }
        for target in targets { mark(target) }
        // An element ends its owner when the rest of the alternate can read nothing (positional
        // FIRST of the rest holds ε).
        while let owner = work.popLast() {
            var alternate = owner.alt
            while let alt = alternate {
                var element = alt.seq
                while let e = element, e.kind != .END {
                    if e.seq?.first.hasEpsilon == true {
                        if e.kind == .N, let lhs = e.alt { mark(lhs) } else if e.kind.isBracket { mark(e) }
                    }
                    element = e.seq
                }
                alternate = alt.alt
            }
        }
    }
}

// MARK: - LL(2) prediction (LazyCNP.md, section 9)
//
// Where one token of prediction lets several alternates of a decision through, a second token can
// rule some out. Strong LL(2), from the FIRST and FOLLOW sets: per alternate, for each first token
// t₁, the tokens that can come right after it; where the alternate can end, FOLLOW of its owner with
// any second token. Computed for decisions whose one-token sets overlap, and for every `[ ]`, `{ }`
// and `< >` (going on after it, against entering it). Gates, exclusions and predicates are left
// out, so the sets only ever say too much: an alternate is ruled out only when no reading of it can
// begin with the two tokens. A probe target, or anything that can end one, may be followed by
// anything, so after its last token every second token is allowed.

/// One alternate's strong LL(2) set: `next[t₁]` the possible second tokens after t₁; `any` the first
/// tokens after which any second token may come; `all` when anything at all may come.
struct LL2Set: Equatable {
    var next: [Int: TerminalSet] = [:]
    var any = TerminalSet()
    var all = false

    mutating func formUnion(_ other: LL2Set) {
        all = all || other.all
        any.formUnion(other.any)
        for (t, s) in other.next { next[t, default: []].formUnion(s) }
    }
}

extension Grammar {

    func populateLL2() {

        // The decisions: the alternate chains of definitions and brackets.
        var chains: [(owner: GrammarNode, first: GrammarNode)] = []
        var skips: [GrammarNode] = []           // `[ ]`, `{ }`, `< >` occurrences: going on after them
        var seen = Set<ObjectIdentifier>()
        func visitWritten(_ node: GrammarNode) {
            guard seen.insert(ObjectIdentifier(node)).inserted else { return }
            if (node.isLHS || node.kind.isBracket), let a = node.alt { chains.append((node, a)) }
            if node.kind == .OPT || node.kind.isClosure, node.seq != nil { skips.append(node) }
            walkChildren(node, visitWritten)
        }
        for node in allProductions { visitWritten(node) }

        // A chain needs LL(2) when two of its alternates' one-token sets overlap.
        func predicted(_ a: GrammarNode, _ owner: GrammarNode) -> TerminalSet {
            a.first.hasEpsilon ? a.first.terminals.union(owner.follow.terminals) : a.first.terminals
        }
        var wanted: [GrammarNode] = []
        for (owner, first) in chains {
            var alternates: [GrammarNode] = []
            var a: GrammarNode? = first
            while let b = a { alternates.append(b); a = b.alt }
            guard alternates.count > 1 else { continue }
            var seenTokens = TerminalSet(), overlap = false
            for b in alternates {
                let p = predicted(b, owner)
                if !seenTokens.intersection(p).isEmpty || (b.first.hasEpsilon && owner.followedByAnything) { overlap = true }
                seenTokens.formUnion(p)
            }
            if overlap { wanted += alternates }
        }

        func nullable(_ c: GrammarNode) -> Bool {
            switch c.kind {
            case .OPT, .KLN: return true
            case .DO, .POS:
                var a = c.alt
                while let b = a { if b.first.hasEpsilon { return true }; a = b.alt }
                return false
            default: return c.first.hasEpsilon
            }
        }
        // The first token of an alternate is reached through its leading calls, and each of those
        // calls goes on at a known continuation; so the token after it is known in that context, and
        // FOLLOW is needed only where the decision's own alternate ends. A context is what can come
        // after the current chain: a set of tokens, or nil for anything (a probe target's end).
        var contextIDs: [TerminalSet: Int] = [:]
        func contextID(_ c: TerminalSet?) -> Int {
            guard let c else { return 0 }
            if let id = contextIDs[c] { return id }
            let id = contextIDs.count + 1
            contextIDs[c] = id
            return id
        }
        // What can come first from node `m` on, in `context`; nil for anything.
        func firstFrom(_ m: GrammarNode?, _ context: TerminalSet?) -> TerminalSet? {
            guard let m else { return context }
            guard m.first.hasEpsilon else { return m.first.terminals }
            guard let context else { return nil }
            return m.first.terminals.union(context)
        }

        // From node `n` to the first token; at the decision's own END (`ends`), the context supplies
        // the first token and anything may follow it; a call's END belongs to its caller, who goes
        // on after the call. A least fixpoint: a walk in progress (left recursion) answers what is
        // known so far.
        struct WalkKey: Hashable { let node: Int; let ends: Bool; let context: Int }
        var memo: [WalkKey: LL2Set] = [:]
        var inProgress = Set<WalkKey>(), donePass = Set<WalkKey>()
        var changed = false
        func walk(_ n: GrammarNode?, ends: Bool, context: TerminalSet?) -> LL2Set {
            guard let n else { return LL2Set() }
            let key = WalkKey(node: n.number, ends: ends, context: contextID(context))
            if inProgress.contains(key) || donePass.contains(key) { return memo[key] ?? LL2Set() }
            inProgress.insert(key)
            var r = LL2Set()
            switch n.kind {
            case .T, .TI, .C:
                if let next = firstFrom(n.seq, context) { r.next[n.nameID, default: []].formUnion(next) } else { r.any.insert(n.nameID) }
            case .EOS:
                r.any.insert(n.nameID)
            case .B, .EPS, .ALT:
                r = walk(n.seq, ends: ends, context: context)
            case .END:
                // The decision's own alternate ends: the first token comes from what follows its
                // owner, and anything may follow that. (Following the owner's occurrences for the
                // second token prunes more, but lets lazy CNP's private paths run further ahead and
                // its fast-mode gate block more: slower on Swift, LazyCNP.md, section 9.)
                if ends {
                    if let context { r.any = context } else { r.all = true }
                }
            case .N, .DO, .OPT, .KLN, .POS:
                if let callee = n.kind == .N ? n.alt : n, n.seq != nil {
                    // Inside the call, its end is followed by what follows the call here; a loop's
                    // round may also be followed by another round.
                    var inner = firstFrom(n.seq, context)
                    if callee.kind.isClosure, let i = inner { inner = i.union(callee.first.terminals) }
                    var a = callee.alt
                    while let b = a { r.formUnion(walk(b.seq, ends: false, context: inner)); a = b.alt }
                    if nullable(callee) { r.formUnion(walk(n.seq, ends: ends, context: context)) }
                }
            }
            inProgress.remove(key)
            donePass.insert(key)
            if r != memo[key] { memo[key] = r; changed = true }
            return r
        }
        // What follows the decision itself: FOLLOW of its owner (and, for a loop, another round);
        // anything for a probe target or what can end one.
        func ownerContext(_ owner: GrammarNode) -> TerminalSet? {
            if owner.followedByAnything { return nil }
            return owner.kind.isClosure ? owner.follow.terminals.union(owner.first.terminals) : owner.follow.terminals
        }
        var wantedOwner: [ObjectIdentifier: GrammarNode] = [:]
        for (owner, first) in chains {
            var a: GrammarNode? = first
            while let b = a { wantedOwner[ObjectIdentifier(b)] = owner; a = b.alt }
        }
        // Entering a bracket competes with skipping (or leaving) it even when it has one alternate:
        // its alternates need a set too.
        var inWanted = Set(wanted.map(ObjectIdentifier.init))
        for bracket in skips {
            var a = bracket.alt
            while let b = a {
                if inWanted.insert(ObjectIdentifier(b)).inserted { wanted.append(b); wantedOwner[ObjectIdentifier(b)] = bracket }
                a = b.alt
            }
        }
        // Going on after a bracket occurrence ends where its alternate ends: in that owner's context.
        func enclosingContext(_ n: GrammarNode) -> TerminalSet? {
            var x = n.seq
            while let node = x, node.kind != .END { x = node.seq }
            return x?.seq.flatMap(ownerContext) ?? nil
        }
        let skipContexts = skips.map(enclosingContext)
        repeat {
            changed = false
            donePass.removeAll(keepingCapacity: true)
            for a in wanted { _ = walk(a.seq, ends: true, context: ownerContext(wantedOwner[ObjectIdentifier(a)]!)) }
            for (n, context) in zip(skips, skipContexts) { _ = walk(n.seq, ends: true, context: context) }
        } while changed
        for (n, context) in zip(skips, skipContexts) {
            n.ll2Skip = memo[WalkKey(node: n.seq!.number, ends: true, context: contextID(context))]
        }
        for a in wanted {
            a.ll2 = memo[WalkKey(node: a.seq!.number, ends: true, context: contextID(ownerContext(wantedOwner[ObjectIdentifier(a)]!)))]
        }
    }
}
