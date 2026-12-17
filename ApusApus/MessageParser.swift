//
//  MessageParser.swift
//  ApusApus
//
//  Created by Johannes Brands on 2026.03.15.
//

// GLL message parser encapsulating all parsing state.
// Paper: cL = current grammar slot
// Paper: cI — current input position (the current active token)
// Paper: cU — current cluster index (identifies a CRF cluster node together with the nonterminal; its value is the input position where the nonterminal was called)
// Paper: R = pending descriptors, U = processed descriptors
// Paper: dscAdd/dscGet = descriptor operations, ntAdd = nonterminal alternates
// Paper: call = enter (nonterminal), rtn = leave (return from nonterminal)
// Paper: bsrAdd = add BSR element

import OSLog
import Foundation

class MessageParser {

    // MARK: - Per-construction (immutable after init)
    let grammar: Grammar

    // MARK: - Per-parse input
    var input: String = ""

    // MARK: - GLL algorithm state (paper variables)
    var currentParseRoot: GrammarNode!
    var cL: GrammarNode!                    // current grammar slot
    var cI: CharPosition = 0                // current input position
    var cU: CharPosition = 0                // current cluster index
    var cC: ParseCluster!                   // current cluster (its start is cU)

    // MARK: - Lazy CNP (LazyCNP.md, section 2)
    // The highest start of a registered cluster: beyond it no lookup is needed.
    var watermark: CharPosition = 0
    // The highest position a call ran fast at: at or below it, the gate (`fastOwner`) is asked.
    var frontier: CharPosition = -1
    // Per definition (node number): where a fast run of it last returned having read nothing.
    var emptyAt: [CharPosition] = []
    var emptyTouched: [Int] = []            // the stamped entries, reset at the next parse
    // Which path ran a call fast: no call runs fast on two paths (checked only up to the frontier).
    var fastOwner: [ParsePosition: ParseCluster] = [:]
    var reusable: ParseCluster?             // set by `mayGoFast`: another path's private run of the call
    var pathID = 0

    // MARK: - LCNP lex API
    /// Per-terminal lex queries the parser issues at every `.T`/`.TI`/`.C` slot
    /// and every `viable` / `continuationViable` callsite.
    /// Backed by `OnDemandLiteralLexer` against `input` directly: literals via
    /// `hasPrefix`, regex via `prefixMatch`, trivia (whitespace + structured `:`
    /// non-terminal recognisers) via `skipTrivia`.
    var lexer: OnDemandLiteralLexer!

    /// `@preempt(X, N)` viability queries, keyed by the ID of the terminal carrying the annotation:
    /// "can `N` parse starting here?", answered by a memoised speculative recogniser sub-parse.
    /// Built in `prepareInput`; empty for sub-parsers. Consumed by the commit rule in `tokenMatch`.
    var preemptViable: [Int: (CharPosition, CharPosition) -> Bool] = [:]

    /// A speculative recognizer has no local commit before its root. At that one boundary,
    /// lookbehind reads the parent parser at the start of the complete token being considered.
    weak var outerLookbehindParser: MessageParser?
    var outerLookbehindLocalStart: CharPosition?
    var outerLookbehindAnchor: CharPosition?

    /// True when this parser instance is a recogniser sub-parser (structured `:` trivia or
    /// structured `-` lexical nonterminal, prepared with `isSubParser: true`). Such a root is a RECOGNISER: it may
    /// complete at any position (the outer parser supplies the "next token" context). Since the
    /// pop-time follow gate was removed (see the `.END`/`.N` arm of the parse loop), no root is
    /// FOLLOW-gated at all — completion is decided per return edge by `continuationViable`.
    var isSubParser = false
    /// True only for structured `:` / `-` recognizer sub-parsers. These parse inside a token/trivia
    /// island: direct body terminals can suppress leading trivia, normal `=` payloads may skip
    /// trivia, token commits return at content end so the surrounding recognizer owns following
    /// trivia, and outer-tokenization literal munch is disabled so a delimiter like `*/` is not
    /// swallowed by a longer Swift operator token. Speculative recognizers such as `@preempt` keep
    /// the normal lex policy.
    var usesRecognizerLexBoundaries = false

    // MARK: - Lex memoization
    /// `(pos, terminalID) → [LexMatch]` for the answers that MATCH; non-matches are bits in
    /// `lexNoMatch`. Lex queries are pure given the input; the same (pos, terminalID) is asked many
    /// times during a parse (one query per terminal in `first` per `viable` invocation; plus dual
    /// visits to the same position via descriptor re-entry). `forEachLexAnswer` reports both.
    var lexCache: [LexCacheKey: [LexMatch]] = [:]

    // MARK: - Lazy per-position "no match" bits
    /// The lazy cache in front of `lexCache`: per position, the terminals asked there (`lexAsked`)
    /// and those that matched (`lexYes`). A position gets its entry the first time it is asked
    /// about, and a terminal its bit the first time it is lexed there, so nothing is lexed ahead of
    /// need. Entries are numbered in the order positions are first visited; each is `lexWords`
    /// words, one bit per symbol ID, word-aligned so prediction can AND a node's FIRST words with it
    /// (`anyLexes`). `lexEntryOf` maps a position to its entry (−1: not visited). Exact by
    /// construction: the bits record `lex` answers, and `lex` is a pure function of (position,
    /// terminal) on this path, as `lexCache` already assumes.
    /// Not allocated for recogniser sub-parsers (`usesRecognizerLexBoundaries`), which bypass it.
    var lexEntryOf: [Int32] = []
    var lexAsked: [UInt64] = []
    var lexYes: [UInt64] = []
    var contentStartOf: [Int32] = []   // per entry: where the token starts (−1: not yet)
    /// `exclusion(of:)`, per terminal slot (node number).
    var exclusions: [Int: Exclusion] = [:]
    var lexWidth = 0
    var lexWords = 0
    /// The last position `contentStart` was asked about, and its answer.
    var lastTriviaFrom: CharPosition?
    var lastTriviaTo: CharPosition?

    // MARK: - Descriptor management (Paper: R, U)
    var remaining: [Descriptor] = []
    var unique: Set<Descriptor> = []

    // MARK: - Parse statistics
    var failedParses = 0
    var successfullParses = 0
    var descriptorCount = 0
    var duplicateDescriptorCount = 0
    var suppressedDescriptorCount = 0
    /// `APUS_DECISION_STATS=1` (Descriptor.swift): calls that selected an alternative, and the
    /// calls that selected more than one, of the last full parse.
    var decisionCalls = 0
    var decisionLog: [Decision] = []
    var emptyCalls: Set<ParsePosition> = []

    // MARK: - Call Return Forest (Paper: CRF)
    var crf: [ParsePosition: ParseCluster] = [:]

    // MARK: - Binary Subtree Representation (Paper: Υ)
    /// Per-node BSR yields, indexed by `node.number`. Replaces the per-node
    /// `var yield: Set<BinarySpan>` that used to live on `GrammarNode`. With
    /// yields parser-side, the grammar is load-time-immutable: a recursive
    /// sub-parse can run on the same grammar by spinning up a separate
    /// `MessageParser` instance with its own `yields` array.
    var yields: [Set<BinarySpan>] = []
    /// The nodes whose yield set may be non-empty, so a new run empties only those. A recogniser
    /// sub-parse runs over a few tokens; emptying every node's set each time (thousands of them,
    /// with flavors) cost more than the sub-parse itself.
    var touchedYieldNodes: [Int] = []

    var yieldCount = 0
    var yieldAttempts: [String: (new: Int, dup: Int)] = [:]   // `APUS_YIELD_STATS`
    var duplicateYieldNodes: [Int: Int] = [:]

    /// Per-parse flat log of every terminal commit. Each `.T`/`.TI`/`.C` arm
    /// in the main parse loop appends to `commits` and indexes the new entry
    /// in both `commitsByStart` (content start → commit indices) and
    /// `commitsByEnd` (content end → commit indices). Two indices into one
    /// store keep the commit data single-sourced; the indices are pointers,
    /// not copies. `commitsByEnd` powers `previousKindIDs(at:distance:)` for
    /// token lookbehind; `commitsByStart` powers
    /// `terminalImage(startingAt:)` for diagnostic / AST readers.
    var commits: [TerminalCommit] = []
    var commitsByStart: [CharPosition: [Int]] = [:]
    var commitsByEnd: [CharPosition: [Int]] = [:]

    // MARK: - Error reporting, captures the furthest the parse has progressed before a mismatch occurred
    var furthestMismatchIndex: CharPosition = 0
    var furthestMismatchSlot: GrammarNode!
    var furthestMismatchExpectedIDs = TerminalSet()
    /// The terminals expected where the parse got furthest, by name.
    var furthestMismatchExpected: Set<String> { grammar.names(of: furthestMismatchExpectedIDs) }

    // MARK: - Initialization

    init(grammar: Grammar) {
        self.grammar = grammar
    }

    // MARK: - Parse API

    /// `root` defaults to `grammar.root` (full parse); pass a structured `:` non-terminal
    /// to run a sub-parse for trivia recognition. `start` defaults to
    /// `input.startIndex`; pass a `CharPosition` to seed the GLL at a different
    /// position. Yields end up in `self.yields` indexed by `node.number`;
    /// callers read accepting end positions via `yield(of: root)`.
    ///
    /// Composed of `prepareInput` (per-input setup, runs once per input) and
    /// `runGLL` (per-call state reset + GLL loop, can run many times against
    /// the same prepared input). Trivia recogniser closures use exactly this
    /// split: their sub-parser is prepared once, then `runGLL` is called per
    /// recogniser invocation — that's what keeps the per-call cost minimal.
    func parse(input: String, root: GrammarNode? = nil, start: CharPosition? = nil) {
        prepareInput(input: input, isSubParser: root != nil)
        runGLL(root: root ?? grammar.root, start: start ?? 0)
    }

    /// Per-call: reset GLL state, seed root cluster, run the GLL loop. Reads
    /// from the already-prepared lex stack. Multiple invocations on the same
    /// prepared input are cheap — only this routine runs per recogniser call.
    func runGLL(root: GrammarNode, start: CharPosition) {
        currentParseRoot = root
        commits.removeAll(keepingCapacity: true)
        commitsByStart.removeAll(keepingCapacity: true)
        commitsByEnd.removeAll(keepingCapacity: true)
        let origin = start
        cL = nil; cI = origin; cU = origin
        unique = []; remaining = []
        failedParses = 0; successfullParses = 0
        descriptorCount = 0; duplicateDescriptorCount = 0; suppressedDescriptorCount = 0
        if root === grammar.root { decisionCalls = 0; decisionLog.removeAll(keepingCapacity: true); emptyCalls.removeAll(keepingCapacity: true) }
        crf = [:]; yieldCount = 0
        // Size the BSR yields array to THIS grammar's node count. Node numbers
        // are compact per grammar ([0, nodeCount)), assigned by a per-load
        // `GrammarBuild` counter, so this array is exactly large enough to index
        // any node in `grammar` and never grows with the number of grammars loaded.
        // Reset to empty sets — cheaper than reallocating every parse since
        // `Set<BinarySpan>.removeAll(keepingCapacity:)` retains backing buffers.
        if yields.count < grammar.nodeCount {
            yields = Array(repeating: [], count: grammar.nodeCount)
        } else {
            for i in touchedYieldNodes { yields[i].removeAll(keepingCapacity: true) }
        }
        touchedYieldNodes.removeAll(keepingCapacity: true)
        furthestMismatchIndex = origin
        furthestMismatchSlot = currentParseRoot
        furthestMismatchExpectedIDs = []

        // Set up root cluster (root may be a structured-token non-terminal for a sub-parse)
        let rootCluster = ParseCluster(currentParseRoot, at: origin)
        crf[rootCluster.key] = rootCluster
        cC = rootCluster
        watermark = origin
        frontier = -1
        // Sized once per grammar, reset where touched: sub-parses (trivia, structured tokens) run
        // `runGLL` very often, so an array the size of the grammar per run is too dear.
        if emptyAt.count < grammar.nodeCount {
            emptyAt = Array(repeating: -1, count: grammar.nodeCount)
        } else {
            for n in emptyTouched { emptyAt[n] = -1 }
        }
        emptyTouched.removeAll(keepingCapacity: true)
        fastOwner.removeAll(keepingCapacity: true)
        pathID = 0

        // Seed initial descriptors (Paper: ntAdd for start symbol)
        addDescriptorsForAlternates(cluster: rootCluster, i: origin)

        // Run GLL algorithm
        nextDescriptor: while getDescriptor() {
            while true {
                // A parse predicate or `@left`/`@right` question is asked where this slot starts
                // (`slotProbes`).
                if !cL.slotProbes.isEmpty { for target in cL.slotProbes { probe(target, at: cI) } }
                switch cL.kind {
                case .EPS:
                    step(over: cL, to: cI)
                case .B:
                    if boundaryMatches(cL, at: cI) {
                        step(over: cL, to: cI)
                    } else {
                        recordMismatch(expected: [cL.nameID])
                        continue nextDescriptor
                    }
                case .T, .TI, .C:
                    let matches = tokenMatch()
                    if matches.isEmpty {
                        recordMismatch(expected: [cL.nameID])
                        continue nextDescriptor
                    }
                    if matches.count == 1 {
                        // Single match — continue in place (hot path).
                        let m = matches[0]
                        recordCommit(terminalID: cL.nameID, triviaStart: cI, start: m.start, end: m.end, triviaEnd: m.triviaEnd)
                        step(over: cL, to: m.triviaEnd)
                    } else {
                        // Multi-match fork: one continuation descriptor per distinct end position
                        // (`tokenMatch` keeps every `@preempt` split up to the committed one).
                        for m in matches {
                            addYield(L: cL, i: cU, k: cI, j: m.triviaEnd)
                            recordCommit(terminalID: cL.nameID, triviaStart: cI, start: m.start, end: m.end, triviaEnd: m.triviaEnd)
                            addDescriptor(L: cL.seq!, cluster: cC, i: m.triviaEnd)
                        }
                        continue nextDescriptor
                    }
                case .N:
                    if !enter() { continue nextDescriptor }
                case .ALT:
                    // ALT nodes are always skipped by e.g. cL = cL.seq!
                    fatalError(#function + ": ALT should not happen in \(String(describing: cL))")
                case .DO, .POS:
                    if !enterBracket(bracket: cL) { continue nextDescriptor }
                case .OPT, .KLN:
                    // OPT/KLN: also offer skip-past-bracket path (they're nullable).
                    // Use the same viability predicate as return replay so an optional
                    // at the end of a production can skip to END.
                    if !enterOptional(bracket: cL) { continue nextDescriptor }
                case .END:
                    // the seq link of an END node always points back to a starting bracket node (N, DO, OPT, POS, KLN)
                    let bracket = cL.seq!

                    switch bracket.kind {
                    case .N:
                        // END.seq is the *start* of the production, so a .N here is always
                        // the LHS nonterminal — never a RHS reference. `resolveGrammarNodeLinks`
                        // only passes a .N as `parent` when it is not isRHS, and isLHS ⟺ seq == nil.
                        checkInvariant(bracket.isLHS, "END.seq resolved to a RHS nonterminal: \(bracket)")
                        // No pop-time follow gate. Removed 2026-09-19 after the LCNP papers and
                        // measurement agreed:
                        //
                        //   • "Multiple Lexicalisation — A Java Based Study" specifies the
                        //     end-of-rule step as PER-CHILD: "For each child (Y ::= νX · µ, l) of
                        //     (X, cU), provided that valid(cI, predict(µ, Y)) is true, a descriptor
                        //     … is created". `predict(µ, Y)` is the CONTINUATION's predict set —
                        //     that is `continuationViable`, applied inside `leave`. LCNP has no
                        //     global-`follow(X)` gate here. (The `I[cI] ∈ follow(X)` pop guard is
                        //     from the EBNF paper, a different variant; ApusApus follows LCNP.)
                        //   • The global test was also strictly weaker: `FIRST(continuation) ⊆
                        //     FOLLOW(X)`, so it pruned nothing `leave` does not, and it cost 2.882s of
                        //     a 3.76s `Oracle.swift` parse because ApusApus has no precomputed `tΣᵢ`
                        //     and must probe `follow(X)` one terminal at a time.
                        //
                        // Removing it REDUCES total lexing: `continuationViable` absorbs part of the
                        // load (32,899 → 93,384 misses) while all sites together drop 480,059 →
                        // 391,857, because per-edge FIRST sets are subsets of the FOLLOW union and
                        // `cachedLex` dedupes them. `Oracle.swift` 3.77s → 1.03s.
                        //
                        // Diagnostics are not lost: `leave` records `recordSuppressedContinuation`
                        // per rejected edge, which is finer-grained than the old whole-completion
                        // `recordMismatch`. `leave` writes the completion's yield.
                        if !leave(X: bracket) { continue nextDescriptor }
                    case .DO, .OPT, .KLN, .POS:
                        if !leaveBracket(bracket: bracket) { continue nextDescriptor }
                   default:
                        fatalError("\(#function) unexpected bracket kind at END seq link \(bracket.kind)")
                    }
                case .EOS:
                    // Unreachable: the .EOS root is only a placeholder until ApusParser
                    // overwrites `grammar.root` with the start nonterminal. A bare `break`
                    // here would leave the switch but not the `while true`, i.e. hang
                    // silently — fail loudly instead, as the .ALT arm does.
                    fatalError(#function + ": EOS should not happen in \(String(describing: cL))")
                }
            }
        }

        // For a sub-parse (root != grammar.root), the caller reads yield(of: root) directly to
        // discover accepting end positions.
        successfullParses = acceptingEnds(of: currentParseRoot, from: origin).count

        // Skip the diagnostic prints for sub-parses (structured recogniser runs);
        // they fire at every trivia-skip position and drown out the console.
        guard root === grammar.root else { return }
        reportParse()
    }
}
