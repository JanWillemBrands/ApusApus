//
//  MessageParser+Results.swift
//  ApusApus
//
//  Created by Johannes Brands on 2026.03.15.
//

// What a parse leaves for its readers (Oracle, DerivationBuilder, the SwiftSyntax converter, the
// tests): the terminal commit log and the questions about text and trivia it answers, and the
// accepting ends of the BSR yields.

import Foundation

/// One terminal commit recorded by the parse loop's `.T`/`.TI`/`.C` arm.
/// Carries the four positions that fully describe the commit's span in the
/// source (modeled on swift-syntax's per-token position quartet):
///
///   - `triviaStart` — start of leading trivia (= previous commit's
///                     `triviaEnd`, or parse origin for the first commit)
///   - `start`       — content start (after leading trivia)
///   - `end`         — content end (before trailing trivia)
///   - `triviaEnd`   — cursor position after trailing-trivia handling; the parser cursor advances
///                     here and the next commit's `triviaStart` equals this
///
/// Image of the terminal:   `input[start ..< end]`
/// Leading trivia text:     `input[triviaStart ..< start]`
/// Trailing trivia text, when consumed by this parser mode: `input[end ..< triviaEnd]`
///
/// Used by `terminalImage(startingAt:)`, `previousKindIDs(at:distance:)`, and
/// `boundaryMatches` (`<s>`/`>s<`/`<n>`/`>n<`, token lookaround).
struct TerminalCommit {
    let terminalID: Int
    let triviaStart: CharPosition
    let start: CharPosition
    let end: CharPosition
    let triviaEnd: CharPosition
    /// Shape of the trailing trivia `input[end ..< triviaEnd]`, classified once when the commit is
    /// recorded. Layout gates and the converter's operator boundness read this instead
    /// of re-scanning the gap text.
    let gap: GapFacts
}

/// What a trivia gap between two tokens contains. The single classifier for every consumer that
/// asks "is there whitespace / a line break / a comment between these tokens?" (TODO.md item 7).
struct GapFacts: OptionSet, Hashable {
    let rawValue: UInt8
    /// Any trivia at all (whitespace or comment).
    static let nonEmpty  = GapFacts(rawValue: 1 << 0)
    /// A `\n` or `\r` anywhere in the gap, including inside a comment.
    static let lineBreak = GapFacts(rawValue: 1 << 1)
    /// A `//` or `/* … */` comment. Trivia is whitespace and comments only, so any `/` is one.
    static let comment   = GapFacts(rawValue: 1 << 2)

    init(rawValue: UInt8) { self.rawValue = rawValue }

    /// Classify a slice that consists of trivia only. Per scalar, like swiftc: `"\r\n"` is ONE
    /// `Character`, equal to neither `"\n"` nor `"\r"`, so a CRLF gap would lose its line break.
    init(classifying gap: Substring) {
        var facts: GapFacts = []
        for ch in gap.unicodeScalars {
            facts.insert(.nonEmpty)
            if ch == "\n" || ch == "\r" { facts.insert(.lineBreak) }
            else if ch == "/" { facts.insert(.comment) }
        }
        self = facts
    }

    /// The layout gates: `<s>` some trivia, `>s<` none, `<n>` a line break, `>n<` no line break.
    func satisfies(_ boundary: String) -> Bool {
        switch boundary {
        case "<s>": return contains(.nonEmpty)
        case ">s<": return !contains(.nonEmpty)
        case "<n>": return contains(.lineBreak)
        case ">n<": return !contains(.lineBreak)
        default: fatalError("GapFacts.satisfies: unexpected boundary \(boundary)")
        }
    }
}

extension MessageParser {

    /// The ends of `root`'s readings from `origin` that accept the input: the input's end, or an end
    /// followed only by trivia (an EOS lex at `j` trivia-skips and matches iff it reaches the end).
    /// This makes comment-only and trailing-comment inputs succeed against rules like
    /// `topLevelDeclaration = statements?`. The one definition of "the parse accepts": the parse
    /// count, the Oracle, `DerivationBuilder` and the tests all use it.
    func acceptingEnds(of root: GrammarNode, from origin: CharPosition) -> Set<CharPosition> {
        var ends = Set<CharPosition>()
        for y in yield(of: root) where y.i == origin {
            if y.j == input.endPosition || !lexer.lex(at: y.j, terminalID: grammar.eosID).isEmpty { ends.insert(y.j) }
        }
        return ends
    }

    /// Read accessor for consumers (Oracle, diagrams, tests). Inside the
    /// parser/BSR hot path we use direct `yields[node.number]` access.
    @inline(always)
    final func yield(of node: GrammarNode) -> Set<BinarySpan> {
        yields[node.number]
    }

    /// Exact source slice of the terminal that committed starting at the
    /// given position, or `nil` if no terminal committed there. The argument
    /// is the BSR-aligned start (= parser cursor at lex time = `triviaStart`
    /// of the commit), matching what AST/diagram traversal hands out. The
    /// returned slice spans `[triviaStart, contentEnd)` — i.e. leading trivia
    /// plus content, but no trailing trivia — preserving the pre-refactor
    /// contract. Multiple commits at the same start (ambiguous parses) are
    /// resolved by returning the longest. Replaces the eager-scanner's
    /// `tokens[idx].image` lookup.
    func terminalImage(startingAt triviaStart: CharPosition) -> Substring? {
        guard let idxs = commitsByStart[triviaStart], !idxs.isEmpty else { return nil }
        let longestEnd = idxs.map { commits[$0].end }.max()!
        return input[positions: triviaStart..<longestEnd]
    }

    /// Exact CONTENT of the one commit identified by a BSR tile: the terminal's
    /// own id plus both of its boundaries. Leading/trailing trivia excluded —
    /// the slice is `[start, end)`, not `terminalImage`'s `[triviaStart, end)`.
    ///
    /// Unlike `terminalImage(startingAt:)` this needs no longest-match guess.
    /// The commit log is a SUPERSET of the accepted derivation (it holds
    /// terminals from derivations that later died), so a position alone is
    /// ambiguous — on `1.5` both the float `1.5` and a shorter `1` may have
    /// committed at the same start. A tile names which terminal ended where, so
    /// the commit is uniquely determined and dead readings cannot leak in.
    func terminalContent(terminalID: Int, triviaStart: CharPosition, triviaEnd: CharPosition) -> Substring? {
        guard let idxs = commitsByStart[triviaStart] else { return nil }
        for i in idxs {
            let c = commits[i]
            if c.terminalID == terminalID && c.triviaEnd == triviaEnd {
                return input[positions: c.start..<c.end]
            }
        }
        return nil
    }

    // MARK: - Content spans and gap facts (TODO.md item 7)
    //
    // A yield spans `[triviaStart, triviaEnd)` of its tokens: content PLUS the trailing trivia of its
    // last token. Readers that want the text or the layout around a span ask here instead of
    // trimming or re-scanning source text. Several commits can end at one position (alternative
    // lexicalisations); these pick the one with the LATEST content end, i.e. the smallest trailing
    // gap — the same existential choice `boundaryMatches` makes.

    private func latestContentCommit(endingAt position: CharPosition) -> TerminalCommit? {
        guard let idxs = commitsByEnd[position], !idxs.isEmpty else { return nil }
        return idxs.map { commits[$0] }.max { $0.end < $1.end }
    }

    /// The source text of `[from, to)` without leading and trailing trivia.
    func contentText(from: CharPosition, to: CharPosition) -> Substring {
        guard from < to else { return input[positions: from..<from] }
        let start = commitsByStart[from].flatMap { $0.map { commits[$0].start }.min() } ?? from
        let end = latestContentCommit(endingAt: to)?.end ?? to
        return start < end ? input[positions: start..<end] : input[positions: from..<from]
    }

    /// Shape of the trivia that ends at `position` (the gap after the token before it), or nil when
    /// no token ends there (start of input).
    func gapFacts(endingAt position: CharPosition) -> GapFacts? {
        latestContentCommit(endingAt: position)?.gap
    }

    /// Last content character of the token whose trivia ends at `position`.
    func lastContentCharacter(endingAt position: CharPosition) -> Character? {
        guard let c = latestContentCommit(endingAt: position), c.start < c.end else { return nil }
        return input[input.index(before: input.index(at: c.end))]
    }

    /// Content of the longest token starting at `triviaStart` — `terminalImage(startingAt:)`
    /// without its leading trivia. Prefer `terminalContent(terminalID:triviaStart:triviaEnd:)` when
    /// the tile (terminal and end) is known.
    func tokenContent(startingAt triviaStart: CharPosition) -> Substring? {
        guard let idxs = commitsByStart[triviaStart], !idxs.isEmpty else { return nil }
        let c = idxs.map { commits[$0] }.max { $0.end < $1.end }!
        return input[positions: c.start..<c.end]
    }

    /// True when `range` holds trivia only (whitespace and comments), by the lexer's own definition.
    func isTriviaOnly(_ range: Range<CharPosition>) -> Bool {
        lexer.skipTrivia(from: range.lowerBound) >= range.upperBound
    }

    @inline(always)
    final func recordCommit(terminalID: Int, triviaStart: CharPosition, start: CharPosition, end: CharPosition, triviaEnd: CharPosition) {
        let idx = commits.count
        commits.append(TerminalCommit(terminalID: terminalID, triviaStart: triviaStart, start: start, end: end,
                                      triviaEnd: triviaEnd, gap: GapFacts(classifying: input[positions: end..<triviaEnd])))
        // Index by `triviaStart` — the position the parser cursor was at when
        // this commit started. This matches the BSR yield's `k` (= cI at lex
        // time), so AST/diagram consumers that get a position from the BSR
        // can look up the commit directly. `commitsByEnd` is keyed by
        // `triviaEnd` — the position the parser cursor advances to.
        commitsByStart[triviaStart, default: []].append(idx)
        commitsByEnd[triviaEnd, default: []].append(idx)
    }
}
