//
//  GrammarNode.swift
//  ApusApus
//
//  Created by Johannes Brands on 20/05/2024.
//

/*
 EOS    end of string ("$")
 T      terminal (singleton, case sensitive)
 TI     terminal (singleton, case insensitive)
 C      terminal character
 B      terminal builtin (whitespace, comment, etc)
 EPS    empty string ("ε" or "")
 N      nonterminal
 ALT    start of alternate
 END    end of alternate
 DO     group ()
 OPT    optional []
 POS    one or more <>
 KLN    zero or more (Kleene) {}
 
 END.seq references the start of production 'N' or closest 'DO', 'OPT', 'POS', or 'KLN' bracket
 END.alt references its alternate start 'ALT'
 */

import OSLog
import Foundation

enum GrammarNodeError: Error {
    case undefinedNonTerminal(name: String, definedAsTerminal: Bool)
}

enum GrammarNodeKind { case EOS, T, TI, C, B, EPS, N, ALT, END, DO, OPT, POS, KLN }

enum Disambiguation: String { case shortest, longest, left, right }

/// One `@left` / `@right` on an alternate. `targets` empty means "this production itself"
/// (associativity); non-empty names the nonterminals forbidden in that child position
/// (argument-indexed priority). See `GrammarNode.associativityFilters`.
struct ChildPositionFilter {
    let direction: Disambiguation   // .left = forbid as the RIGHTMOST child, .right = LEFTMOST
    let targets: [String]
    /// The productions `targets` name, as the parser probes them: the flavor instance a reference at
    /// the alternate's place would get (`specializeFlavors`), else the original. Set at grammar load
    /// (`Grammar.prepareParsePredicates`).
    var targetNodes: [GrammarNode] = []
}

/// One leading `>!>(N)` / `>?>(N)` predicate on an alternate, `N` a NONTERMINAL.
/// See `GrammarNode.forwardPredicates`.
struct ForwardPredicate {
    let targetName: String
    let negated: Bool
    /// The production the parser probes: the flavor instance a reference at the alternate's place
    /// would get (`specializeFlavors`), else the original. Set at grammar load
    /// (`Grammar.prepareParsePredicates`); nil only for an undefined target.
    var target: GrammarNode? = nil
}

/// Structured predicate for `.B` boundary nodes. Layout boundaries still use `name`
/// directly; token lookaround uses this payload plus `boundaryPredicateBS` after
/// grammar symbol resolution.
enum BoundaryPredicate {
    case tokenLookahead(positive: Bool, kinds: Set<String>)
    case tokenLookbehind(positive: Bool, kinds: Set<String>, distance: Int)
}

/// Per-grammar-build scratch state, created fresh for each grammar load and
/// threaded through `resolveGrammarNodeLinks`. Each load owns its own instance,
/// so numbering is isolated by construction — no shared static to race on under
/// concurrent loads, and node numbers stay compact per grammar ([0, nodeCounter)).
final class GrammarBuild {  // TODO: why is this a final class and not a struct?
    var nodeCounter = 0
}

extension GrammarNodeKind {
    var isTerminal: Bool { self == .T || self == .TI || self == .C || self == .B }
    var isBracket:  Bool { self == .DO || self == .OPT || self == .KLN || self == .POS }
    var isLeaf:     Bool { isTerminal || self == .EPS }
    var isClosure:  Bool { self == .KLN || self == .POS }
}

final class GrammarNode {

    /// this is to give GrammarNodes access to their grammar
    static weak var grammar: Grammar?
    
    /// a unique number identifying each node, used in BSR yield
    var number = 0
    
    /// Integer ID from `Grammar.symbolToID`, set by `assignNameIDs()`.
    /// Only meaningful for terminal-like nodes (.T, .TI, .C, .B, .EOS, .EPS);
    /// nonterminals keep the default -1. Used by `tokenMatch()` for O(1) integer comparison.
    var nameID: Int!
    
    let kind: GrammarNodeKind
    let name: String

    /// True for LHS non-terminals declared with `:` — their parse result is
    /// consumed as trivia rather than emitted to the outer BSR. Recognised at
    /// trivia-skip time via a recursive `MessageParser` sub-instance.
    var isTrivia: Bool = false
    
    var alt, seq: GrammarNode?
    init(kind: GrammarNodeKind, name: String, alt: GrammarNode? = nil, seq: GrammarNode? = nil) {
        self.kind = kind
        self.name = name
        self.alt = alt
        self.seq = seq
    }

    var actions: [String] = []  // stores semantic actions
    var signature: String?      // function signature text (params, throws, return) for .N nodes
    var locals: [String] = []   // local declarations for generated function  TODO: can this be removed ???
    
    /// first is a positional prediction set: the tokens that can appear at this
    /// position in the sequence, including look-through of nullable elements.
    /// During FIRST/FOLLOW propagation (Grammar.handleBracket), ε is removed
    /// from OPT/KLN and replaced by the continuation's FIRST (concatenation rule).
    /// This means first does NOT contain ε for OPT/KLN, even though they are
    /// intrinsically nullable. Use isNullable for nullability checks instead.
    var first:      TerminalSet = []
    var follow:     TerminalSet = []
    var ambiguous:  TerminalSet = []

    /// Exclusion set for Schrödinger dual suppression.
    /// When an excluded terminal matches the same end as a candidate, the
    /// parser suppresses that candidate. A terminal's is its annotation (`excludeNames`); the others
    /// are propagated from there (`Grammar.propagateExcludeSets`).
    var exclude:    TerminalSet = []
    /// The `---("if" "let" ...)` annotation as written: terminal names, made `exclude` once every
    /// terminal has its ID (`Grammar.assignNameIDs`).
    var excludeNames: Set<String> = []
    /// Named exclusion sets from `---( setName )`, expanded into `excludeNames` right after the
    /// grammar text is parsed (`ApusParser.expandExclusionSetReferences`).
    var excludeSetReferences: [String] = []

    /// The terminals of FIRST whose leading trivia this slot suppresses when predicting (rare):
    /// they are lexed per terminal, with suppression (`Grammar.populatePrediction`).
    var firstSlow:  TerminalSet = []
    /// On an alternate of a decision whose one-token sets overlap, its
    /// strong LL(2) set (`Grammar.populateLL2`); nil where no second token is asked.
    var ll2: LL2Set?
    /// On a `[ ]`, `{ }` or `< >` occurrence, the strong LL(2) set of going on after it
    /// (skipping it, or leaving the loop), against entering it.
    var ll2Skip: LL2Set?
    /// A parse predicate's target, or something that can end one: a probe of it may be followed by
    /// any token, so `viable` lets a nullable alternate through whatever comes next
    /// (`Grammar.prepareParsePredicates`). FOLLOW itself is left alone; LL(1) diagnostics read it.
    var followedByAnything = false
    /// Productions the parser calls as probes when it reaches this slot (`MessageParser.probe`), so
    /// the forest holds the answer to a question asked here: on an alternate's first slot the targets
    /// of its `>?>`/`>!>`; on a first body symbol those of `@right( N, … )`; on a last body symbol
    /// those of `@left( N, … )` and, for a bare `@left`, the alternate's own owner
    /// (Grammar.prepareParsePredicates).
    var slotProbes: [GrammarNode] = []

    /// Structured payload for `.B` sequence boundaries such as token lookaround.
    /// Layout boundaries (`<s>`, `>s<`, `<n>`, `>n<`) leave this nil and use `name`.
    var boundaryPredicate: BoundaryPredicate?
    /// The token kinds of `boundaryPredicate`, by ID (`Grammar.assignNameIDs`).
    var boundaryKinds: TerminalSet = []

    /// Alternate-level `@prefer` annotation. Captured at parse time on the `.ALT`
    /// node heading the alternate (prefix, right after `=` or `|`). Resolved by the
    /// Oracle (`PreferRule`): among the alternates of one nonterminal that derive
    /// the same parent node (same `(i,j)` span), the preferred alternate(s) win and
    /// the non-preferred siblings' yields are pruned.
    var isPreferred: Bool = false

    /// Alternate-level `@avoid` annotation — the negative dual of `@prefer`, ALWAYS on the
    /// `.ALT` node heading an alternate (prefix, right after `=`, `|`, or an opening
    /// `(`/`[`/`{`/`<`). "Avoid this alternate": it loses to its siblings that are not
    /// avoided, wherever one covers the same `(i,j)` (Oracle `registerPrefer`). The skip of a
    /// `[ … ]` or `{ … }` is not a sibling; `@shortest` prefers that.
    var isAvoided: Bool = false


    /// Parse predicate on an alternate — a leading `>!>(N)` / `>?>(N)` whose
    /// operand `N` is a NONTERMINAL. Captured on the `.ALT` node heading the alternate.
    /// The Oracle prunes the alternate's reading at its start position `i` when `N` does
    /// derive (`>!>`, negated) or does not derive (`>?>`, positive) at `i` —
    /// a Way-1 BSR query.
    /// See `Ambiguity.md`. (Postfix `>->`/`>+>` with a TERMINAL
    /// operand remains the parse-time token gate in `factor()`.)
    /// REPEATABLE, and they compose as a CONJUNCTION — every predicate must hold, exactly like the
    /// containment predicates below. One gate per alternate could not express "not a declaration AND
    /// not an attribute" (see `statement` in `Swift.apus`).
    var forwardPredicates: [ForwardPredicate] = []

    /// Scoped flavor annotations (`@setFlavor`/`@clearFlavor`/`@requiresFlavor`/`@rejectsFlavor`).
    /// Compiled away at grammar load by `Grammar.specializeFlavors()`: the parser never
    /// reads them. See `Parser Flavors Specialization.md`.
    var flavorAdd: UInt64 = 0
    var flavorRemove: UInt64 = 0
    var requiredFlavors: UInt64 = 0
    var rejectedFlavors: UInt64 = 0

    /// On a specialized LHS copy `X⟨m⟩`: the original production `X` and the flavors `m`
    /// (already projected onto the bits relevant to `X`). `nil`/`0` on original nodes.
    var origin: GrammarNode?
    var instanceFlavors: UInt64 = 0
    /// `@flavors(m …)` on an LHS: the flavors in scope for this nonterminal. An occurrence
    /// passes only these of its flavors into the nonterminal; every other bit is dropped.
    var flavorScope: UInt64 = 0

    /// `@left` / `@right` on an ALTERNATE — a child-position filter in the SDF sense.
    ///
    /// With no operand it is associativity: this production may not occur as its own right
    /// (`@left`) / own left (`@right`) child. With operands it is SDF's argument-indexed
    /// PRIORITY: none of the named nonterminals may occur as that child.
    ///
    ///     E = @left E "+" E | number .                   // `1+2+3` is `(1+2)+3`
    ///     f = @right(literalExpression) p trailingClosures .   // `1 {}` has a literal callee
    ///
    /// Several may stack on one alternate, so an alternate can forbid both itself and a listed
    /// nonterminal in the same child position. Alternate-level only, like
    /// `@prefer`/`@avoid`.
    ///
    /// Unlike a pivot preference this reaches NESTED instances at DIFFERENT spans, where there is
    /// no single span with two pivots to rank. See `AssociativityFilterRule`.
    var associativityFilters: [ChildPositionFilter] = []

    /// Terminal occurrence belongs directly to a structured `:` / `-` recognizer body and should
    /// match at the exact parser cursor instead of skipping leading trivia first. Normal `=`
    /// payloads reached from that body keep the default trivia skip.
    var suppressesLeadingTrivia: Bool = false

    /// Structured `-` lexical-nonterminal. The LHS production is recognized by a GLL sub-parse at
    /// lex time and emitted as a SINGLE token (like structured `:` trivia, but a token not trivia). References
    /// to it in other productions resolve to a terminal (`.T`) — the outer parser never sees the
    /// body characters, so they can't be re-read (e.g. a regex body can't alias an operator
    /// sequence). Mirrors swift-syntax's lexer committing to one `/…/` token.
    var isLexicalToken: Bool = false

    static var sizeofSets = 0
    
    /// Whether this node is intrinsically nullable (can derive ε).
    /// Per Definition 6 of "GLL syntax analysers for EBNF grammars":
    /// FIRST([ψ]) = FIRST(ψ) ∪ {ε} and FIRST({ψ}) = FIRST(ψ) ∪ {ε}
    /// OPT and KLN are always nullable by definition.
    var isNullable: Bool {
        switch kind {
        case .OPT, .KLN: return true
        default: return first.hasEpsilon
        }
    }
    
    // BSR yields moved to `MessageParser.yields`, indexed by `node.number`.
    // Keeps the grammar load-time-immutable and lets multiple parsers (or a
    // recursive sub-parse) share a grammar without state collisions.
    
    var disambiguation: Disambiguation? // TODO:  this seems not to be used
}

extension GrammarNode {
    /// LHS nonterminal: defines a production rule (has .alt chain, no .seq)
    var isLHS: Bool { kind == .N && seq == nil }
    
    /// RHS nonterminal: reference inside a sequence (has .seq, .alt → LHS definition)
    var isRHS: Bool { kind == .N && seq != nil }
    
    /// Collect the symbols of an alternate's body: walk .seq chain until .END.
    /// Call on an ALT node.
    var bodySymbols: [GrammarNode] {
        var symbols: [GrammarNode] = []
        var s = seq
        while let n = s {
            if n.kind == .END { break }
            symbols.append(n)
            s = n.seq
        }
        return symbols
    }
    
    /// Find the END node inside a bracket's first alternate body.
    var bracketEndNode: GrammarNode? {
        guard kind.isBracket else { return nil }
        var node = alt?.seq
        while let n = node {
            if n.kind == .END { return n }
            node = n.seq
        }
        return nil
    }
}

extension GrammarNode: Hashable {
    static func == (lhs: GrammarNode, rhs: GrammarNode) -> Bool {
        lhs.number == rhs.number
    }
    func hash(into hasher: inout Hasher) {
        hasher.combine(number)
    }
}

extension GrammarNode: CustomStringConvertible {
    
    var description: String { number.description }

    var kindName: String {
        "." + String(describing: self.kind).prefix(3)
    }
}

extension GrammarNode {
    /// Deep copy of a production subtree, for flavor specialization. Only valid BEFORE
    /// `resolveGrammarNodeLinks`, while every production is still a tree: it follows `.seq` and
    /// the `.alt` of LHS/ALT/bracket nodes, but an RHS nonterminal's `.alt` is a reference to
    /// another production and is copied as a pointer. `number`/`nameID` are assigned later.
    /// Every stored property must be copied here; a new property added to `GrammarNode` needs
    /// a line below.
    func copySubtree() -> GrammarNode {
        let copy = GrammarNode(kind: kind, name: name)
        copy.isTrivia = isTrivia
        copy.actions = actions
        copy.signature = signature
        copy.locals = locals
        copy.excludeNames = excludeNames
        copy.excludeSetReferences = excludeSetReferences
        copy.boundaryPredicate = boundaryPredicate
        copy.isPreferred = isPreferred
        copy.isAvoided = isAvoided
        copy.forwardPredicates = forwardPredicates
        copy.flavorAdd = flavorAdd
        copy.flavorRemove = flavorRemove
        copy.requiredFlavors = requiredFlavors
        copy.rejectedFlavors = rejectedFlavors
        copy.origin = origin
        copy.instanceFlavors = instanceFlavors
        copy.flavorScope = flavorScope
        copy.associativityFilters = associativityFilters
        copy.suppressesLeadingTrivia = suppressesLeadingTrivia
        copy.isLexicalToken = isLexicalToken
        copy.disambiguation = disambiguation
        copy.seq = seq?.copySubtree()
        copy.alt = isRHS ? alt : alt?.copySubtree()
        return copy
    }

    // sets the .seq and .alt links for END nodes
    func resolveGrammarNodeLinks(parent: GrammarNode?, alternate: GrammarNode?, build: GrammarBuild) {
        number = build.nodeCounter
        build.nodeCounter += 1
        switch kind {
        case .EOS, .T, .TI, .C, .B, .EPS:
            seq?.resolveGrammarNodeLinks(parent: parent, alternate: alternate, build: build)
        case .N:
            if isRHS {
                seq?.resolveGrammarNodeLinks(parent: parent, alternate: alternate, build: build)
            } else {
                alt?.resolveGrammarNodeLinks(parent: self, alternate: alternate, build: build)
            }
        case .ALT:
            seq?.resolveGrammarNodeLinks(parent: parent, alternate: self, build: build)
            alt?.resolveGrammarNodeLinks(parent: parent, alternate: alternate, build: build)
        case .DO, .POS, .OPT, .KLN:
            alt?.resolveGrammarNodeLinks(parent: self, alternate: alternate, build: build)
            seq?.resolveGrammarNodeLinks(parent: parent, alternate: alternate, build: build)
        case .END:
            seq = parent
            alt = alternate
        }
    }
}

extension GrammarNode {
    /// Is this the implicit group of a loop round? A loop `{ τ }` / `< τ >` / `x*` / `x+` is
    /// built as `{ ( τ ) }` (`ApusParser.loopRound`): its one alternative is a group, followed by
    /// the END of that alternative, whose link leads back to the loop. Printing leaves this group
    /// out. (Only meaningful once `resolveGrammarNodeLinks` has linked END nodes.)
    var isLoopRound: Bool {
        kind == .DO && seq?.kind == .END && seq?.seq?.kind.isClosure == true
    }

    // when called on a lhs nonterminal GrammarNode this generates its full EBNF grammar
    func ebnf() -> String {
        var s = ""
        switch kind {
        case .EOS, .EPS:
            s += name + " "
            if let seq { s += seq.ebnf() }
        case .T, .TI, .C, .B:
            s += "\"" + name + "\" "
            if let seq { s += seq.ebnf() }
        case .N:
            if let seq { // rhs
                s += name + " " + seq.ebnf()
            } else { // lhs
                if let alt {
                    s += name + " = " + alt.ebnf() + "."
                }
            }
        case .ALT:
            if let seq { s += seq.ebnf() }
            if let alt { s +=  "| " + alt.ebnf() }
        case .END:
            break
        case .DO:
            if let alt { s += isLoopRound ? alt.ebnf() : "( " + alt.ebnf() + ") " }
            if let seq { s += seq.ebnf() }
        case .OPT:
            if let alt { s += "[ " + alt.ebnf() + "] " }
            if let seq { s += seq.ebnf() }
        case .POS:
            if let alt { s += "< " + alt.ebnf() + "> " }
            if let seq { s += seq.ebnf() }
        case .KLN:
            if let alt { s += "{ " + alt.ebnf() + "} " }
            if let seq { s += seq.ebnf() }
        }
        return s
    }
}


extension GrammarNode {
    // EBNF dotted-slot rendering (diagnostics only). This used to keep four
    // process-global statics as recursion scratch, which was a data race once
    // tests run in parallel. State is now threaded locally, so `emit`/`ebnfDot`
    // are pure and reentrant — safe to call from any thread.
    enum Exit: Error { case endOfToplevel }

    func emit(into ebnf: inout String, dottedSlot: GrammarNode) throws {
        let middleDot = "\u{00B7}"
        switch kind {
        case .EOS, .T, .TI, .C, .B, .EPS:
            ebnf += name
            if self == dottedSlot { ebnf += middleDot }
            if let seq { try seq.emit(into: &ebnf, dottedSlot: dottedSlot) }
        case .N:
            if let seq { // rhs
                ebnf += name
                if self == dottedSlot { ebnf += middleDot }
                try seq.emit(into: &ebnf, dottedSlot: dottedSlot)
            } else { // lhs
                ebnf += name
            }
        case .ALT:
            if self == dottedSlot { ebnf += middleDot }
            if let seq { try seq.emit(into: &ebnf, dottedSlot: dottedSlot) }
            if let alt {
                ebnf +=  "|"
                try alt.emit(into: &ebnf, dottedSlot: dottedSlot)
            }
        case .END:
            if self == dottedSlot { ebnf += middleDot }
            if seq?.kind == .N {
                // this is the end of the top level alternate
                throw Exit.endOfToplevel
            }
        case .DO:
            if let alt {
                if !isLoopRound { ebnf += "(" }
                try alt.emit(into: &ebnf, dottedSlot: dottedSlot)
                if !isLoopRound { ebnf += ")" }
            }
            if self == dottedSlot { ebnf += middleDot }
            if let seq { try seq.emit(into: &ebnf, dottedSlot: dottedSlot) }
        case .OPT:
            if let alt {
                ebnf += "["
                try alt.emit(into: &ebnf, dottedSlot: dottedSlot)
                ebnf += "]"
            }
            if self == dottedSlot { ebnf += middleDot }
            if let seq { try seq.emit(into: &ebnf, dottedSlot: dottedSlot) }
        case .POS:
            if let alt {
                ebnf += "<"
                try alt.emit(into: &ebnf, dottedSlot: dottedSlot)
                ebnf += ">"
            }
            if self == dottedSlot { ebnf += middleDot }
            if let seq { try seq.emit(into: &ebnf, dottedSlot: dottedSlot) }
        case .KLN:
            if let alt {
                ebnf += "{"
                try alt.emit(into: &ebnf, dottedSlot: dottedSlot)
                ebnf += "}"
            }
            if self == dottedSlot { ebnf += middleDot }
            if let seq { try seq.emit(into: &ebnf, dottedSlot: dottedSlot) }
        }
    }

    func toplevels() -> (GrammarNode?, GrammarNode?) {
        // returns the the highest level alternate and the containing nonterminal
        var node = self
        while node.seq != nil {
            if node.kind == .END && node.seq?.kind == .N {
                return (node.alt, node.seq)
            }
            else {
                node = node.seq!
            }
        }
        return (nil, nil)
    }
    
    // generates the dotted ebnf for the toplevel containing alternate of the containing nonterminal
    // the dot is placed after the dottedSlot node:
    //   terminal/nonterminal: dot after the symbol  e.g. S="a"·{"a"}
    //   bracket (KLN etc):    dot after closing }   e.g. S="a"{"a"}·
    //   ALT:                  dot at start of body  e.g. S="a"{·"a"}
    //   END:                  dot at end of body    e.g. S="a"{"a"·}
    func ebnfDot() -> String {
        if kind == .N && seq == nil {
            // a lhs nonterminal
            return name
        } else {
            // construct the ebnf for the toplevel alternate production containing the dot
            var ebnf = ""
            let (toplevelAlternate, containingNonterminal) = toplevels()
            if let tla = toplevelAlternate, let cnt = containingNonterminal {
                try? tla.emit(into: &ebnf, dottedSlot: self)
                return cnt.name + "=" + ebnf
            } else {
                return ebnf
            }
        }
    }
}

extension GrammarNode {
    /// Does predicting this slot with `terminalID` lex it without its leading trivia? True when the
    /// first symbol that can start with the terminal suppresses leading trivia. Grammar data only, so
    /// it is precomputed per node (`firstSlow`).
    func suppressesLeadingTriviaForPrediction(terminalID: Int) -> Bool {
        switch kind {
        case .T, .TI, .C:
            return nameID == terminalID && suppressesLeadingTrivia
        case .ALT:
            // Walk the alternative's `seq` chain in place (what `bodySymbols` collects into an
            // array). This runs for every candidate terminal in `viable`, and the array was 5.6% of
            // a parse (profile 2026-11-17).
            var s = seq
            while let symbol = s, symbol.kind != .END {
                if symbol.first.contains(terminalID) {
                    return symbol.suppressesLeadingTriviaForPrediction(terminalID: terminalID)
                }
                if !symbol.isNullable { break }
                s = symbol.seq
            }
            return false
        case .DO, .OPT, .KLN, .POS:
            // An alternative may start with a bracket, the implicit group of a loop round
            // (`ApusParser.loopRound`) among them: ask the bracket's alternative that can start
            // with this terminal.
            var alternative = alt
            while let a = alternative {
                if a.first.contains(terminalID) {
                    return a.suppressesLeadingTriviaForPrediction(terminalID: terminalID)
                }
                alternative = a.alt
            }
            return false
        default:
            return false
        }
    }
}

/// A set of terminals by ID (`Grammar.symbolToID`), with ε as a flag: FIRST, FOLLOW, exclusions,
/// LL(1) conflicts, lookaround kinds. One bit per terminal in machine words, so prediction can AND
/// a set with the terminals known to lex at a position (`MessageParser.anyLexes`). Names are for
/// the grammar text and for printing only (`Grammar.names(of:)`).
struct TerminalSet: Hashable, Sequence, ExpressibleByArrayLiteral {
    /// Bit `id & 63` of word `id >> 6`; no trailing zero words, so equal sets have equal words.
    private(set) var words: [UInt64] = []
    var hasEpsilon = false

    init() {}

    init(arrayLiteral ids: Int...) {
        for id in ids { insert(id) }
    }

    /// Only ε.
    static let epsilon: TerminalSet = { var s = TerminalSet(); s.hasEpsilon = true; return s }()

    var isEmpty: Bool { !hasEpsilon && words.isEmpty }

    /// The terminals and ε.
    var count: Int { words.reduce(hasEpsilon ? 1 : 0) { $0 + $1.nonzeroBitCount } }

    /// Without ε.
    var terminals: TerminalSet { var s = self; s.hasEpsilon = false; return s }

    func contains(_ id: Int) -> Bool {
        let w = id >> 6
        return w < words.count && words[w] & (1 << UInt64(id & 63)) != 0
    }

    mutating func insert(_ id: Int) {
        let w = id >> 6
        if w >= words.count { words.append(contentsOf: repeatElement(0, count: w + 1 - words.count)) }
        words[w] |= 1 << UInt64(id & 63)
    }

    mutating func remove(_ id: Int) {
        let w = id >> 6
        guard w < words.count else { return }
        words[w] &= ~(1 << UInt64(id & 63))
        trim()
    }

    mutating func formUnion(_ other: TerminalSet) {
        if other.words.count > words.count {
            words.append(contentsOf: repeatElement(0, count: other.words.count - words.count))
        }
        for w in other.words.indices { words[w] |= other.words[w] }
        hasEpsilon = hasEpsilon || other.hasEpsilon
    }

    func union(_ other: TerminalSet) -> TerminalSet { var s = self; s.formUnion(other); return s }

    func intersection(_ other: TerminalSet) -> TerminalSet {
        var s = TerminalSet()
        s.words = zip(words, other.words).map { $0 & $1 }
        s.hasEpsilon = hasEpsilon && other.hasEpsilon
        s.trim()
        return s
    }

    func subtracting(_ other: TerminalSet) -> TerminalSet {
        var s = self
        for w in s.words.indices where w < other.words.count { s.words[w] &= ~other.words[w] }
        s.hasEpsilon = hasEpsilon && !other.hasEpsilon
        s.trim()
        return s
    }

    func isDisjoint(with other: TerminalSet) -> Bool {
        if hasEpsilon && other.hasEpsilon { return false }
        return !zip(words, other.words).contains { $0 & $1 != 0 }
    }

    private mutating func trim() {
        while let last = words.last, last == 0 { words.removeLast() }
    }

    /// The terminal IDs, ascending (ε is not an ID: see `hasEpsilon`).
    func makeIterator() -> Iterator { Iterator(words: words) }

    struct Iterator: IteratorProtocol {
        let words: [UInt64]
        var w = 0
        var bits: UInt64

        init(words: [UInt64]) {
            self.words = words
            bits = words.first ?? 0
        }

        mutating func next() -> Int? {
            while bits == 0 {
                w += 1
                guard w < words.count else { return nil }
                bits = words[w]
            }
            let id = w << 6 | bits.trailingZeroBitCount
            bits &= bits - 1
            return id
        }
    }
}
