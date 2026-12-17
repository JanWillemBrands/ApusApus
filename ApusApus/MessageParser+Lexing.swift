//
//  MessageParser+Lexing.swift
//  ApusApus
//
//  Created by Johannes Brands on 2026.03.15.
//

// The parser's lexing front-end (LCNP: lexing on demand, at the parser's request): per-input
// setup of the lexer and its recognisers, the memoised lex queries, token matching with its
// filters, layout and lookaround gates, and prediction (`viable`, `continuationViable`).

import Foundation

extension MessageParser {

    /// Per-input setup: builds the lex stack, constructs sub-parsers for structured `:`
    /// non-terminals, precomputes layout virtual tokens when the grammar uses
    /// them. Idempotent for repeated calls on the same `input`; the expectation
    /// is that callers (including sub-parsers) call this once per input and then
    /// `runGLL` many times against the prepared state.
    func prepareInput(
        input: String,
        isSubParser: Bool = false,
        usesRecognizerLexBoundaries: Bool = false
    ) {
        // Native UTF-8 storage, so `CharPosition` ↔ `String.Index` is O(1) (a bridged `NSString`
        // may be UTF-16 underneath). Everything below, sub-parsers included, uses this copy.
        var input = input
        input.makeContiguousUTF8()
        self.isSubParser = isSubParser
        self.usesRecognizerLexBoundaries = usesRecognizerLexBoundaries
        self.input = input
        // Positions from the previous input mean nothing in the new one.
        lastTriviaFrom = nil
        lastTriviaTo = nil
        // LCNP lex stack: `OnDemandLiteralLexer` only (Phase E Step 2d retired
        // `LegacyScannerLexAdapter`). All literals and regex terminals serve
        // from `input` directly. `transitions`-annotated terminals lose their
        // mode-gating — documented Python regression.
        // How each terminal kind is matched, by symbol ID. Recognisers (below) take precedence.
        var terminals = [TerminalMatcher?](repeating: nil, count: grammar.symbolToID.count)
        var trivia: [TerminalMatcher] = []
        for (name, pat) in grammar.terminals {
            guard let id = grammar.symbolToID[name] else { continue }
            // Structured `-` lexical nonterminal — its match extent is computed by a GLL sub-parse
            // below, not by a regex/literal, so skip ONLY that registration.
            guard !pat.isLexicalToken, pat.scannerKey == nil else { continue }
            let handWritten = pat.matcherKey.flatMap { ApusRegexLibrary.matchers[$0] }
            if pat.isLiteral {
                terminals[id] = .literal(Array(pat.source.utf8))
            } else if !pat.isSkip {
                terminals[id] = handWritten.map(TerminalMatcher.handWritten) ?? .regex(pat.regex)
            }
            if pat.isSkip, !isSubParser || usesRecognizerLexBoundaries {
                // Trivia (whitespace, line comment, etc.) is available in recognizer
                // sub-parsers too. Direct terminal slots in structured `:` / `-` bodies
                // suppress the leading skip; normal `=` payloads keep it.
                trivia.append(handWritten.map(TerminalMatcher.handWritten) ?? .regex(pat.regex))
            }
        }
        // Build trivia non-terminal recognisers for each structured `:` LHS in the
        // grammar. Each recogniser owns a sub-parser instance prepared on the
        // *same* input as the outer parser; the closure calls `sub.runGLL`
        // (cheap) rather than `sub.parse` (rebuilds everything). Skipped for
        // sub-parsers themselves — they'd recurse infinitely.
        if !isSubParser {
            for (_, nt) in grammar.nonTerminals where nt.isTrivia {
                let sub = MessageParser(grammar: grammar)
                sub.prepareInput(input: input, isSubParser: true, usesRecognizerLexBoundaries: true)
                let recogniser: (CharPosition) -> CharPosition? = { pos in
                    sub.runGLL(root: nt, start: pos)
                    let ends = sub.yield(of: nt).lazy.filter { $0.i == pos }.map(\.j)
                    return ends.max()
                }
                trivia.append(.recogniser(recogniser))
            }
        }
        // Lexical-nonterminal recognisers for each structured `-` LHS. Same sub-parse machinery as
        // the structured `:` trivia recognisers, but keyed by the terminal kind ID and used by the
        // lexer to
        // emit ONE token spanning the sub-parse's longest accept from `pos`. Skipped for
        // sub-parsers (would recurse). The sub-parser strips no trivia (isSubParser), so the
        // body is matched character-tight — right for whitespace-sensitive constructs like regex.
        if !isSubParser {
            for (name, nt) in grammar.nonTerminals where nt.isLexicalToken {
                guard let id = grammar.symbolToID[name] else { continue }
                let sub = MessageParser(grammar: grammar)
                sub.prepareInput(input: input, isSubParser: true, usesRecognizerLexBoundaries: true)
                terminals[id] = .recogniser { pos in
                    sub.runGLL(root: nt, start: pos)
                    return sub.yield(of: nt).lazy.filter { $0.i == pos }.map(\.j).max()
                }
            }
        }
        // Parse-scoped `@builder` terminals (`ApusRegexLibrary.scannedTerminals`): one scanner per
        // factory key for this input, shared by the terminals with that key. Served through the same
        // one-token recogniser slot. Sub-parsers get their own instances.
        var scanners: [String: any ApusTokenScanner] = [:]
        for (name, pat) in grammar.terminals {
            guard let key = pat.scannerKey, let id = grammar.symbolToID[name],
                  let make = ApusRegexLibrary.scannerFactories[key] else { continue }
            let scanner = scanners[key] ?? make()
            scanners[key] = scanner
            terminals[id] = .recogniser { [input] pos in
                scanner.match(terminal: name, in: input, at: input.index(at: pos)).map(input.position(of:))
            }
        }
        // `@preempt(X, N)` viability recognisers, keyed by the ID of the terminal carrying the
        // annotation: "can `N` parse starting at `pos`?" A SPECULATIVE recogniser sub-parse — an
        // `isSubParser` root is not FOLLOW/EOF-gated, so this answers the purely
        // LEXICAL question independently of whether the enclosing parse can continue afterwards. That
        // is the whole point: in `_ = ^/"/"` the regex `/"/` is perfectly well-formed, yet the main
        // parse can never complete it because the trailing `"` leaves nothing legal to follow.
        // Mirrors swift's `scanRegexLiteral`. Memoised per position, so the cost is one sub-parse per
        // distinct candidate split point. Skipped for sub-parsers (would recurse).
        preemptViable.removeAll(keepingCapacity: true)
        if !isSubParser {
            for (name, pat) in grammar.terminals {
                guard let tid = grammar.symbolToID[name],
                      let targetName = pat.preemptConstruct,
                      let target = grammar.nonTerminals[targetName] else { continue }
                let sub = MessageParser(grammar: grammar)
                sub.prepareInput(input: input, isSubParser: true)
                var memo: [CharPosition: [CharPosition: Bool]] = [:]
                preemptViable[tid] = { [weak self] tokenStart, splitPoint in
                    if let hit = memo[tokenStart]?[splitPoint] { return hit }
                    sub.outerLookbehindParser = self
                    sub.outerLookbehindLocalStart = splitPoint
                    sub.outerLookbehindAnchor = tokenStart
                    sub.runGLL(root: target, start: splitPoint)
                    let viable = sub.yield(of: target).contains { $0.i == splitPoint }
                    memo[tokenStart, default: [:]][splitPoint] = viable
                    return viable
                }
            }
        }
        // Phase G: synthetic layout tokens (Python INDENT/DEDENT, etc.) are
        // resolved by `OnDemandLiteralLexer` from a precomputed source-position
        // table instead of being injected into `tokens[]`. Gated on
        // `grammar.usesInjectedLayoutTokens` so non-layout grammars allocate
        // nothing. Sub-parsers for structured tokens skip the precompute — synthetic
        // tokens live at the outer parse level only.
        var virtualTokensAt: [CharPosition: [Int]] = [:]
        if grammar.usesInjectedLayoutTokens, !isSubParser,
           let indentKindID = grammar.symbolToID[">>|"],
           let dedentKindID = grammar.symbolToID["|<<"] {
            virtualTokensAt = computeVirtualLayoutTokens(
                input: input,
                indentKindID: indentKindID,
                dedentKindID: dedentKindID,
                bracketPairs: [("(", ")"), ("[", "]"), ("{", "}")]
            )
        }
        // Maximal-munch default (longest-across; see TODO #0). The grammar
        // declares literal-munch terminals with `@literalMunch` (identifier,
        // operator, …); a literal is suppressed when one has a strictly longer
        // match at the same start. Collect those terminal
        // IDs; the runtime prefix-match lives in `OnDemandLiteralLexer.lex`.
        var literalMunchIDs: [Int] = []
        
        // `@preempt(X, …)`: terminal ID → the ID of the terminal `X` whose start
        // positions define the split points. Terminal-keyed (not char-keyed) so
        // split discovery still follows the grammar's token definitions; parser
        // viability decides which offered split points survive.
        var preemptStartByID: [Int: Int] = [:]
        for (name, pat) in grammar.terminals {
            guard let id = grammar.symbolToID[name] else { continue }
            if pat.isLiteralMunch { literalMunchIDs.append(id) }
            if let st = pat.preemptStart, let stID = grammar.symbolToID[st] {
                preemptStartByID[id] = stID
            }
        }
        lexer = OnDemandLiteralLexer(
            input: input,
            terminals: terminals,
            trivia: trivia,
            preemptStartByID: preemptStartByID,
            literalMunchIDs: literalMunchIDs,
            eosID: grammar.eosID,
            virtualTokensAt: virtualTokensAt
        )
        lexCache.removeAll(keepingCapacity: true)
        lexAsked.removeAll(keepingCapacity: true)
        lexYes.removeAll(keepingCapacity: true)
        contentStartOf.removeAll(keepingCapacity: true)
        lastTriviaFrom = nil
        lastTriviaTo = nil
        if usesRecognizerLexBoundaries {
            lexWidth = 0
            lexWords = 0
            lexEntryOf = []
        } else {
            lexWidth = grammar.symbolToID.count
            lexWords = (lexWidth + 63) / 64
            lexEntryOf = [Int32](repeating: -1, count: input.utf8.count + 1)
        }
    }

    /// An EXCLUDED terminal's matches at `pos`, without literal munch, for the `---( )` check in
    /// `tokenMatch`. Excluded LITERALS (the keyword case) never get here: `tokenMatch` compares
    /// their bytes with the candidate's. What remains is rare enough to need no cache (removing it
    /// cost nothing measurable, 2026-11-18). Leading trivia comes from `contentStart`, shared by all questions about
    /// one position.
    final func exclusionLex(at pos: CharPosition, terminalID: Int, suppressesLeadingTrivia: Bool) -> [LexMatch] {
        lexer.lex(at: pos, terminalID: terminalID, suppressesLeadingTrivia: suppressesLeadingTrivia,
                  appliesLiteralMunch: false,
                  contentStart: suppressesLeadingTrivia ? nil : contentStart(at: pos))
    }

    @inline(always)
    final func cachedLex(
        at pos: CharPosition,
        terminalID: Int,
        suppressesLeadingTrivia: Bool = false
    ) -> [LexMatch] {
        if suppressesLeadingTrivia || usesRecognizerLexBoundaries {
            // Sparse side-channel for structured recognizer bodies. Keep the hot cache key
            // unchanged for ordinary lex queries; exact-start slots and sub-parser roots are rare.
            return lexer.lex(
                at: pos,
                terminalID: terminalID,
                suppressesLeadingTrivia: suppressesLeadingTrivia,
                consumesTrailingTrivia: !usesRecognizerLexBoundaries,
                appliesLiteralMunch: !usesRecognizerLexBoundaries
            )
        }
        // A known non-match is one bit: no hashing, no allocation. Matches (≈ 2% of the answers)
        // live in `lexCache`, and have their bit in `lexYes`.
        let word = lexEntry(at: pos) * lexWords + terminalID >> 6
        let mask: UInt64 = 1 << UInt64(terminalID & 63)
        if lexAsked[word] & mask != 0 {
            if lexYes[word] & mask == 0 { return [] }
            return lexCache[LexCacheKey(pos: pos, terminalID: terminalID)] ?? []
        }
        let result = lexer.lex(at: pos, terminalID: terminalID, contentStart: contentStart(at: pos))
        lexAsked[word] |= mask
        if !result.isEmpty {
            lexYes[word] |= mask
            lexCache[LexCacheKey(pos: pos, terminalID: terminalID)] = result
        }
        return result
    }

    /// Does some terminal of `set`, other than those of `except`, lex at `pos`? First the terminals
    /// already known to lex there (a word-wise AND with the position's bits), then only those never
    /// asked there, lexed one by one. The same answer as asking `cachedLex` for each terminal.
    final func anyLexes(_ set: TerminalSet, except: TerminalSet = [], at pos: CharPosition) -> Bool {
        let words = set.words
        let skip = except.words
        @inline(__always) func asked(_ w: Int) -> UInt64 { w < skip.count ? words[w] & ~skip[w] : words[w] }
        if usesRecognizerLexBoundaries {
            // Recogniser sub-parsers bypass the per-position bits.
            for w in words.indices {
                var bits = asked(w)
                while bits != 0 {
                    let terminalID = w << 6 | bits.trailingZeroBitCount
                    bits &= bits - 1
                    if !cachedLex(at: pos, terminalID: terminalID).isEmpty { return true }
                }
            }
            return false
        }
        let base = lexEntry(at: pos) * lexWords
        for w in words.indices where asked(w) & lexYes[base + w] != 0 { return true }
        for w in words.indices {
            var unknown = asked(w) & ~lexAsked[base + w]
            while unknown != 0 {
                let terminalID = w << 6 | unknown.trailingZeroBitCount
                unknown &= unknown - 1
                if !cachedLex(at: pos, terminalID: terminalID).isEmpty { return true }
            }
        }
        return false
    }

    /// Every lex answer recorded on the cached path, matches and non-matches alike, for reports
    /// (`DecisionStatisticsTests`).
    func forEachLexAnswer(_ body: (LexCacheKey, [LexMatch]) -> Void) {
        for (key, matches) in lexCache { body(key, matches) }
        for (pos, entry) in lexEntryOf.enumerated() where entry >= 0 {
            for terminalID in 0..<lexWidth {
                let word = Int(entry) * lexWords + terminalID >> 6
                let mask: UInt64 = 1 << UInt64(terminalID & 63)
                if lexAsked[word] & mask != 0, lexYes[word] & mask == 0 {
                    body(LexCacheKey(pos: pos, terminalID: terminalID), [])
                }
            }
        }
    }

    /// The entry of `pos`, added on first use.
    @inline(__always)
    final func lexEntry(at pos: CharPosition) -> Int {
        let entry = Int(lexEntryOf[pos])
        if entry >= 0 { return entry }
        let new = lexAsked.count / lexWords
        lexEntryOf[pos] = Int32(new)
        lexAsked.append(contentsOf: repeatElement(0, count: lexWords))
        lexYes.append(contentsOf: repeatElement(0, count: lexWords))
        contentStartOf.append(-1)
        return new
    }

    /// Where the real token starts at `pos`, i.e. `skipTrivia(from: pos)` — remembered for the LAST
    /// position only.
    ///
    /// Deliberately ONE pair rather than a dictionary. `viable` asks every terminal in a FIRST
    /// set about the same position, consecutively, so a single remembered pair collapses that whole
    /// ~100× fan-out with no allocation and no `String.Index` hashing. A full memo table would pay a
    /// dictionary probe on every lex call to cache a value nothing reads afterwards — the answer is
    /// only wanted while we are working at this position. Positions revisited later by other
    /// descriptors do rescan, which is the deliberate trade.
    @inline(always)
    final private func contentStart(at pos: CharPosition) -> CharPosition {
        if let from = lastTriviaFrom, from == pos, let to = lastTriviaTo { return to }
        // Positions with a lex entry remember theirs: prediction moves between a few positions
        // (a call's and its returns'), so one remembered pair alone rescanned often.
        if lexWords > 0 {
            let entry = lexEntry(at: pos)
            var to = Int(contentStartOf[entry])
            if to < 0 {
                to = lexer.skipTrivia(from: pos)
                contentStartOf[entry] = Int32(to)
            }
            lastTriviaFrom = pos
            lastTriviaTo = to
            return to
        }
        let to = lexer.skipTrivia(from: pos)
        lastTriviaFrom = pos
        lastTriviaTo = to
        return to
    }

    /// The terminal kindIDs whose commit ends exactly at `pos`.
    private func terminalKindIDs(endingAt pos: CharPosition) -> TerminalSet {
        guard let idxs = commitsByEnd[pos] else { return [] }
        var bs = TerminalSet()
        for i in idxs { bs.insert(commits[i].terminalID) }
        return bs
    }

    /// "N visible terminals back from `pos`" expressed over the parser's
    /// commit log. `distance == 1` → kindIDs committed ending at `pos`;
    /// `distance == 2` → kindIDs committed ending at the `triviaStart` of any
    /// commit ending at `pos` (since `commit.triviaStart` is the previous
    /// commit's `end` in steady state); etc. Walks set-unions when multiple
    /// histories arrive at the same position.
    func previousKindIDs(at pos: CharPosition, distance: Int) -> TerminalSet {
        if pos == outerLookbehindLocalStart,
           let parent = outerLookbehindParser,
           let anchor = outerLookbehindAnchor {
            return parent.previousKindIDs(at: anchor, distance: distance)
        }
        var endPositions: Set<CharPosition> = [pos]
        for _ in 1..<distance {
            var next: Set<CharPosition> = []
            for p in endPositions {
                if let idxs = commitsByEnd[p] {
                    for i in idxs { next.insert(commits[i].triviaStart) }
                }
            }
            if next.isEmpty { return [] }
            endPositions = next
        }
        var result = TerminalSet()
        for p in endPositions {
            result.formUnion(terminalKindIDs(endingAt: p))
        }
        return result
    }

    /// Evaluate a boundary node at a parser cursor position. Structured token
    /// lookaround is stored on `.B.boundaryPredicate`; legacy layout boundaries use
    /// the boundary's textual `name`.
    func boundaryMatches(_ boundary: GrammarNode, at position: CharPosition) -> Bool {
        guard let predicate = boundary.boundaryPredicate else {
            return boundaryMatches(boundary.name, at: position)
        }
        switch predicate {
        case .tokenLookahead(let positive, _):
            if position >= input.endPosition {
                let matches = boundary.boundaryKinds.contains(grammar.eosID)
                return positive ? matches : !matches
            }
            let matches = anyLexes(boundary.boundaryKinds, at: position)
            return positive ? matches : !matches
        case .tokenLookbehind(let positive, _, let distance):
            let previous = previousKindIDs(at: position, distance: distance)
            let matches = !previous.isDisjoint(with: boundary.boundaryKinds)
            return positive ? matches : !matches
        }
    }

    /// Evaluate a layout boundary operator at a parser cursor position.
    /// Boundaries are predicates over the *trivia gap* between the previous
    /// committed terminal's content end and the current cursor — i.e. they
    /// ask "what (if anything) did `skipTrivia` skip to get the cursor here?".
    ///
    /// Each commit in `commitsByEnd[position]` carries `end` (literal/regex
    /// end before trailing-trivia skipping). The slice
    /// `input[end..<position]` is exactly the trivia text the lexer skipped,
    /// and the boundary semantics reduce to predicates on that slice. Multi-history GLL can produce multiple commits at the same
    /// position; they are alternative lexicalisations, so the check is EXISTENTIAL
    /// (any one commit whose gap satisfies the boundary is enough — see the comment in the body).
    /// The gap shape comes from `TerminalCommit.gap` (classified once at commit time); the
    /// departing-trivia path uses the same classifier, so both paths share one definition.
    ///
    /// End-of-input rule for `<n>`: when `position == input.endIndex`, treat
    /// the boundary as satisfied unconditionally — languages that use `<n>`
    /// as a statement terminator accept end-of-file in lieu of a final
    /// newline.
    func boundaryMatches(_ boundary: String, at position: CharPosition) -> Bool {
        if boundary == "<n>", position == input.endPosition { return true }
        guard let idxs = commitsByEnd[position], !idxs.isEmpty else {
            // No prior commit has advanced the cursor to this position yet
            // (e.g. at the very start of input or the first token of a fresh
            // clause). Use the *departing* trivia — the gap the lexer would
            // skip FROM this position to reach the next token's content start.
            let contentStart = lexer.skipTrivia(from: position)
            return GapFacts(classifying: input[positions: position..<contentStart]).satisfies(boundary)
        }
        // EXISTENTIAL over the commits ending here, not universal. Under multi-lex the commits
        // sharing a `triviaEnd` are ALTERNATIVE lexicalisations — disjuncts, not conjuncts — and this
        // check cannot know which one the current derivation used. Requiring ALL to satisfy let one
        // alternative VETO another: in `_ = /\ /` the commits at 7 are `regexEscape[5,7]` (the escaped
        // space, gap empty → `>s<` holds) and the literal `"\\"[5,6]` (backslash only, so the space is
        // trailing trivia → `>s<` fails), and the second killed the first. That also broke
        // MONOTONICITY: adding a surviving lexicalisation could REMOVE a parse, which is why deleting
        // the FOLLOW-derived predict filter (which happened to prune the loser) wrongly rejected
        // `_ = /\ /`. Existential restores it — more commits can only ever make a boundary pass.
        return idxs.contains { commits[$0].gap.satisfies(boundary) }
    }

    /// Can the alternate `slot` of `bracket` start at `cI`? Its leading gates must hold, and
    /// some terminal that LCNP can lex at `cI` is in
    ///   FIRST(slot)  ∨  (mayBeEmpty ∧ ε ∈ FIRST(slot) ∧ FOLLOW(bracket))
    /// `mayBeEmpty` is false where the bracket rule forbids an empty round (see
    /// `addDescriptorsForAlternates`).
    ///
    /// Phase D Step 3: the Schrödinger `---(…)` exclude semantic is now a
    /// per-end LCNP filter — for each candidate terminal in the predict set,
    /// suppress its matches whose end coincides with an excluded terminal's
    /// match at this position.
    func viable(slot: GrammarNode, bracket: GrammarNode, mayBeEmpty: Bool) -> Bool {
        // The alternate's leading zero-width gates (`>n<`, `<s>`, `>+>(…)`, …) must hold here. FIRST
        // looks through them, so without this an alternate whose gate fails is selected and dies at
        // the gate. Exact: the parse loop applies the same `boundaryMatches` (and records the
        // gate's yield there, which is why the gate is evaluated again).
        var gate = slot.seq
        while let g = gate, g.kind == .B {
            if !boundaryMatches(g, at: cI) { return false }
            gate = g.seq
        }
        func anyTerminalMatches(in set: TerminalSet) -> Bool {
            for kID in set {
                let suppresses = slot.suppressesLeadingTriviaForPrediction(terminalID: kID)
                let matches = cachedLex(at: cI, terminalID: kID, suppressesLeadingTrivia: suppresses)
                if matches.contains(where: { m in
                    slot.exclude.isEmpty
                        || !isExcluded(m, terminalID: kID, by: slot, at: cI, suppressesLeadingTrivia: suppresses)
                }) { return true }
            }
            return false
        }

        // Word-wise (`anyLexes`) when no excluded terminal lexes here, so the exclusion removes
        // nothing; the rare terminals predicted without their leading trivia one by one. Otherwise
        // per terminal, with the exclusion.
        if slot.exclude.isEmpty || !anyLexes(slot.exclude, at: cI) {
            if anyLexes(slot.first, except: slot.firstSlow, at: cI) { return true }
            for kID in slot.firstSlow where !cachedLex(at: cI, terminalID: kID, suppressesLeadingTrivia: true).isEmpty {
                return true
            }
            guard mayBeEmpty, slot.first.hasEpsilon else { return false }
            if bracket.followedByAnything { return true }
            return slot.firstSlow.isEmpty ? anyLexes(bracket.follow, at: cI) : anyTerminalMatches(in: bracket.follow)
        }
        if anyTerminalMatches(in: slot.first) { return true }
        if mayBeEmpty, slot.first.hasEpsilon,
           bracket.followedByAnything || anyTerminalMatches(in: bracket.follow) { return true }
        return false
    }

    /// Match the current terminal against the input at cI.
    ///
    /// Asks the memoizing lex cache for matches of `cL.nameID` at `cI`, then
    /// applies the parser-level filters the LCNP API doesn't see:
    ///   - `---(…)` exclusion: suppress candidates whose end coincides with an
    ///     excluded terminal.
    ///
    /// Phase C Step 2: returns the full set of distinct matches so the main
    /// parse loop can fork descriptors over them. Each match carries `start`
    /// (content start after leading-trivia skip), `end` (content end), and
    /// `triviaEnd` (the parser cursor advance position).
    /// The parse loop records all of these in the commit log so boundary
    /// checks (`<s>`/`>s<`/`<n>`/`>n<`) can answer trivia-gap questions and
    /// image extraction can recover the exact source slice.
    func tokenMatch() -> [LexMatch] {
        var matches = cachedLex(
            at: cI,
            terminalID: cL.nameID,
            suppressesLeadingTrivia: cL.suppressesLeadingTrivia
        )
        guard !matches.isEmpty else { return [] }

        // `@preempt(X, N)` COMMIT. The first operand only OFFERS shorter
        // readings; this keeps the earliest one whose construct `N` genuinely
        // parses and discards non-viable offers. If no offered split is viable,
        // maximal munch keeps only the longest match.
        if matches.count > 1, let viable = preemptViable[cL.nameID] {
            let maxEnd = matches.map(\.end).max()!
            let splitEnds = Set(matches.map(\.end)).filter { $0 < maxEnd }.sorted()
            if let commitEnd = splitEnds.first(where: { viable(cI, $0) }) {
                matches = matches.filter { $0.end <= commitEnd }
            } else {
                matches = matches.filter { $0.end == maxEnd }
            }
        }

        // Exclude: `---(…)`.
        if !cL.exclude.isEmpty {
            matches = matches.filter {
                !isExcluded($0, terminalID: cL.nameID, by: cL, at: cI, suppressesLeadingTrivia: cL.suppressesLeadingTrivia)
            }
            if matches.isEmpty { return [] }
        }

        // Distinct end positions, first-seen order for determinism. Today the
        // lex sources mostly return one match (or duplicates with the same end
        // via Schrödinger duals); the deduped vector keeps the API ready for
        // variable-length regex matches without changing behaviour now.
        var seen: Set<CharPosition> = []
        var result: [LexMatch] = []
        result.reserveCapacity(matches.count)
        for m in matches where seen.insert(m.triviaEnd).inserted {
            result.append(m)
        }
        return result
    }

    /// Is `m`, a match of `terminalID` at `pos`, excluded by `slot`'s `---( … )`? It is when an
    /// excluded terminal other than `terminalID` lexes at `pos` with the same start and end. The one
    /// exclusion test: matching (`tokenMatch`), prediction (`viable`) and `explainNoMatch` ask it.
    ///
    /// The question is about the candidate's TEXT, so `@literalMunch` is not applied: a `@preempt`
    /// split piece (`=` from `=/0/`) is shorter than the operator's maximal match, which would
    /// otherwise hide the excluded literal. An excluded LITERAL (the keyword case) lexes with the
    /// same start and end exactly when the candidate's bytes are that literal, the comparison `lex`
    /// makes (with its keyword-boundary guard, so `let` does not match `letx`); only the literals of
    /// the candidate's length can be it.
    final func isExcluded(_ m: LexMatch, terminalID: Int, by slot: GrammarNode, at pos: CharPosition,
                          suppressesLeadingTrivia: Bool) -> Bool {
        let exclusion = exclusion(of: slot)
        let length = m.end - m.start
        if length < exclusion.literalsByLength.count {
            for literal in exclusion.literalsByLength[length]
            where literal.id != terminalID && lexer.bytesMatch(literal.bytes, at: m.start) {
                return true
            }
        }
        for eID in exclusion.others where eID != terminalID {
            for em in exclusionLex(at: pos, terminalID: eID, suppressesLeadingTrivia: suppressesLeadingTrivia)
            where em.start == m.start && em.end == m.end {
                return true
            }
        }
        return false
    }

    /// A slot's exclusion (`---( … )`), sorted for `isExcluded`: its excluded literals by byte
    /// length, and its other excluded terminals. Built per parser on first use (the literals'
    /// bytes are the lexer's).
    struct Exclusion {
        var literalsByLength: [[(id: Int, bytes: [UInt8])]] = []
        var others: [Int] = []
    }

    final func exclusion(of slot: GrammarNode) -> Exclusion {
        if let known = exclusions[slot.number] { return known }
        var exclusion = Exclusion()
        for eID in slot.exclude {
            if case .literal(let literal)? = lexer.terminals[eID] {
                while exclusion.literalsByLength.count <= literal.count { exclusion.literalsByLength.append([]) }
                exclusion.literalsByLength[literal.count].append((eID, literal))
            } else {
                exclusion.others.append(eID)
            }
        }
        exclusions[slot.number] = exclusion
        return exclusion
    }

    /// Test whether a continuation grammar slot can proceed with input at the
    /// given position. Used to suppress descriptors on a return (`resume`)
    /// when the continuation cannot match. Conservative: returns true for
    /// nullable, END, EPS, and zero-width boundaries to avoid false rejections.
    func continuationViable(continuation start: GrammarNode, at position: CharPosition) -> Bool {
        var continuation = start
        // Leading zero-width gates must hold here (exact, as in the parse loop).
        while continuation.kind == .B {
            if !boundaryMatches(continuation, at: position) { return false }
            continuation = continuation.seq!
        }
        // Structural nodes that don't consume input are always viable
        if continuation.kind == .END || continuation.kind == .EPS { return true }
        // Nullable continuation: can't determine without enclosing FOLLOW context
        if continuation.first.hasEpsilon { return true }
        // FIRST word-wise (`anyLexes`), the rare terminals predicted without their leading trivia
        // one by one.
        if anyLexes(continuation.first, except: continuation.firstSlow, at: position) { return true }
        for kID in continuation.firstSlow where !cachedLex(at: position, terminalID: kID, suppressesLeadingTrivia: true).isEmpty {
            return true
        }
        return false
    }
}
