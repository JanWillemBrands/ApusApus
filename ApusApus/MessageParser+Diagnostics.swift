//
//  MessageParser+Diagnostics.swift
//  ApusApus
//
//  Created by Johannes Brands on 2026.03.15.
//

// Error reporting (the furthest mismatch), the per-parse report, and the multi-lex trace
// (`APUS_TRACE_LEX=1`).

import Foundation

extension MessageParser {

    /// The report after a full parse: statistics when asked for, and why it failed.
    func reportParse() {
        if yieldStats {
            print(yieldReport())
        }
        // `APUS_TRACE_LEX=1` fires INDEPENDENTLY of `parseReports`: when chasing a file-scale
        // failure you want the multi-lex fan without the per-parse summary noise.
        if traceLex && successfullParses == 0 { dumpFailureDiagnostics() }
        // ...and skip them entirely unless reporting is on. Under the test suites
        // this fires once per parse; see `parseReports` in OutputTools.swift.
        guard parseReports else { return }
        print(
            "\nmatched:", successfullParses,
            "  failed:", failedParses,
            "  crf size:", crf.count,
            "  descriptors:", descriptorCount,
            "  duplicateDescriptors:", duplicateDescriptorCount,
            "  suppressedDescriptors:", suppressedDescriptorCount
        )
        if successfullParses == 0 {
            let position = input.linePosition(of: furthestMismatchIndex)
            let foundSnippet = sourceSnippet(at: furthestMismatchIndex)
            let expected = furthestMismatchExpected.sorted().joined(separator: ", ")
            print("""
                no parse found at \(position)
                found content: '\(foundSnippet)'
                grammar context: \(furthestMismatchSlot.ebnfDot())
                expected: \(expected)
                """)
            explainNoMatch(slot: furthestMismatchSlot, at: furthestMismatchIndex)
            dumpRecentCommits()
        }
    }

    // MARK: - Internal helpers

    func recordMismatch(expected: TerminalSet) {
        guard let slot = cL else { return }
        recordMismatch(expected: expected, at: cI, slot: slot)
    }

    func recordSuppressedContinuation(_ continuation: GrammarNode, at position: CharPosition) {
        recordMismatch(expected: continuation.first, at: position, slot: continuation)
    }

    func recordMismatch(expected: TerminalSet, at position: CharPosition, slot: GrammarNode) {
        let expected = expected.terminals
        guard !expected.isEmpty else { return }
        failedParses += 1
        if position > furthestMismatchIndex {
            furthestMismatchIndex = position
            furthestMismatchSlot = slot
            furthestMismatchExpectedIDs = expected
        } else if position == furthestMismatchIndex {
            furthestMismatchExpectedIDs.formUnion(expected)
        }
    }

    /// Short slice of `input` starting at `pos` for diagnostic output when
    /// the parse failed at `pos`. The parser never committed a terminal
    /// there (that's why the parse failed), so there's no grammar-authoritative
    /// boundary to use — fall back to a Unicode-whitespace stop or a 30-char
    /// cap. This heuristic is intentionally limited to the failure-report
    /// path; everything that runs on a *successful* parse should use
    /// `terminalImage(startingAt:)` for exact boundaries.
    private func sourceSnippet(at pos: CharPosition) -> Substring {
        guard pos < input.endPosition else { return "" }
        var end = pos
        var count = 0
        while end < input.endPosition, count < 30 {
            let ch = input[characterAt: end]
            if ch.isWhitespace || ch.isNewline { break }
            end = input.position(afterCharacterAt: end)
            count += 1
        }
        if end == pos, end < input.endPosition { end = input.position(afterCharacterAt: end) }
        return input[positions: pos..<end]
    }

    // MARK: - Multi-lex diagnostics (APUS_TRACE_LEX=1)
    //
    // `explainNoMatch` answers "why did THIS terminal fail here?". These answer the complementary,
    // position-oriented question that a multi-lexicalising parser actually needs: **what can be
    // lexed here at all, and how far does each reading reach?**
    //
    // Built 2026-09-19 while chasing `ApusToHTML.swift`. Ten guesses at a minimal construct all
    // passed; `explainNoMatch` gave the failing POSITION in one run, and the next question — which
    // lexicalisations of the literal at that position exist and which survive — had no tool. It
    // does now. Kept permanently because the source-file campaign (TODO.md item 2) has 41 failures
    // whose inputs are far too large to bisect by construction.
    //
    // Position-oriented, not slot-oriented, is the point: with on-demand lexing several terminals of
    // DIFFERENT extents can match one position, and a parse can fail because the wrong-length
    // reading is the one that survives. That fan is invisible in a slot-local report.

    /// Every terminal in the grammar that matches at `pos`, with its extents. This is the
    /// multi-lexicalisation fan at a single position.
    func dumpLexicalisations(at pos: CharPosition, label: String = "") {
        print("lex-trace: lexicalisations at \(input.linePosition(of: pos))\(label.isEmpty ? "" : " (\(label))"):")
        var rows: [(String, String)] = []
        for (name, _) in grammar.terminals {
            guard let id = grammar.symbolToID[name] else { continue }
            let matches = cachedLex(at: pos, terminalID: id)
            guard !matches.isEmpty else { continue }
            for m in matches {
                let image = input[positions: m.start..<m.end].replacingOccurrences(of: "\n", with: "⏎")
                rows.append((name, "\(input[positions: m.start..<m.end].count) chars '\(image.prefix(48))'"))
            }
        }
        if rows.isEmpty {
            print("lex-trace:   (nothing matches here)")
        } else {
            // Longest first: maximal munch is usually the intended reading, so a short winner is
            // the interesting case.
            for (name, detail) in rows.sorted(by: { $0.1.count > $1.1.count || ($0.1.count == $1.1.count && $0.0 < $1.0) }) {
                print("lex-trace:   \(name) — \(detail)")
            }
        }
        fflush(stdout)
    }

    /// What the PARSE did at `pos`: committed tokens arriving and departing, and the nonterminals
    /// whose yields cover it. Reveals whether a lexicalisation was merely available or actually used.
    func dumpParsePosition(_ pos: CharPosition, label: String = "") {
        print("lex-trace: parse state at \(input.linePosition(of: pos))\(label.isEmpty ? "" : " (\(label))"):")
        let idToName = Dictionary(grammar.symbolToID.map { ($0.value, $0.key) }, uniquingKeysWith: { a, _ in a })
        if let ending = commitsByEnd[pos], !ending.isEmpty {
            for i in ending {
                let c = commits[i]
                print("lex-trace:   commit ENDING here: \(idToName[c.terminalID] ?? "id\(c.terminalID)") '\(input[positions: c.start..<c.end].replacingOccurrences(of: "\n", with: "⏎").prefix(40))'")
            }
        } else {
            print("lex-trace:   no commit ends here")
        }
        if let starting = commitsByStart[pos], !starting.isEmpty {
            for i in starting {
                let c = commits[i]
                print("lex-trace:   commit STARTING here: \(idToName[c.terminalID] ?? "id\(c.terminalID)") '\(input[positions: c.start..<c.end].replacingOccurrences(of: "\n", with: "⏎").prefix(40))'")
            }
        } else {
            print("lex-trace:   no commit starts here")
        }
        var covering: [String] = []
        for nt in grammar.allProductions {
            for y in yield(of: nt) where y.i <= pos && pos < y.j {
                covering.append("\(Grammar.instanceName(nt, flavors: grammar.flavorNameToBit))[\(y.i)..\(y.j)]")
                break
            }
        }
        print("lex-trace:   \(covering.count) nonterminal yields cover this position\(covering.isEmpty ? "" : ": " + covering.sorted().prefix(20).joined(separator: ", "))")
        fflush(stdout)
    }

    /// Called automatically on a failed parse when `APUS_TRACE_LEX=1`. Dumps the fan and the parse
    /// state at the furthest position the parse reached, which is where a diagnosis starts.
    func dumpFailureDiagnostics() {
        guard traceLex else { return }
        let pos = furthestMismatchIndex
        print("lex-trace: ===== parse FAILED; furthest progress \(input.linePosition(of: pos)) =====")
        print("lex-trace: expected: \(furthestMismatchExpected.sorted().prefix(30).joined(separator: ", "))")
        dumpLexicalisations(at: pos, label: "furthest mismatch")
        dumpParsePosition(pos, label: "furthest mismatch")
        fflush(stdout)
    }

    /// Re-run lex + the `tokenMatch` filters for the failed terminal slot and
    /// print which step zeroed out the match list. This catches diagnostics
    /// like "found '(' / expected '('" where raw lex succeeded, but parser-side
    /// exclusion rejected the branch.
    func explainNoMatch(slot: GrammarNode, at pos: CharPosition) {
        guard [.T, .TI, .C].contains(slot.kind) else { return }
        let id = slot.nameID!
        let posStr = input.linePosition(of: pos)
        print("Match explanation for '\(slot.name)' (id=\(id)) at \(posStr):")

        let raw = cachedLex(at: pos, terminalID: id, suppressesLeadingTrivia: slot.suppressesLeadingTrivia)
        print("  lex: \(raw.count) match(es)")
        for m in raw {
            print("    start=\(input.linePosition(of: m.start)) end=\(input.linePosition(of: m.end)) triviaEnd=\(input.linePosition(of: m.triviaEnd)) image='\(input[positions: m.start..<m.end])'")
        }
        if raw.isEmpty {
            print("  -> lex returned nothing; input does not match this terminal here")
            return
        }

        var survivors = raw

        // The same exclusion test as `tokenMatch`. (`tokenMatch` applies no FOLLOW-based
        // predict filter, so neither does this explanation.)
        if !slot.exclude.isEmpty {
            survivors = survivors.filter {
                !isExcluded($0, terminalID: id, by: slot, at: pos, suppressesLeadingTrivia: slot.suppressesLeadingTrivia)
            }
            print("  after exclude:    \(survivors.count)")
            if survivors.isEmpty { return }
        } else {
            print("  after exclude:    \(survivors.count)  (no exclude on this terminal)")
        }

        if !survivors.isEmpty {
            print("  -> terminal survives tokenMatch filters; failure is probably in a later slot or nonterminal return")
        }
    }

    /// Print the last `count` terminal commits in append order. Each line
    /// shows source position, terminal ID, terminal name, and the image
    /// slice (no surrounding trivia). Intended for failure diagnostics —
    /// gives a quick view of what the parser most recently consumed before
    /// getting stuck.
    func dumpRecentCommits(_ count: Int = 10) {
        let start = max(0, commits.count - count)
        guard start < commits.count else {
            print("Recent commits: (none — parse failed before committing any terminal)")
            return
        }
        let idToName = Dictionary(uniqueKeysWithValues: grammar.symbolToID.map { ($0.value, $0.key) })
        print("Recent \(commits.count - start) of \(commits.count) terminal commits:")
        for c in commits[start...] {
            let image = input[positions: c.start..<c.end]
            let pos = input.linePosition(of: c.start)
            let name = idToName[c.terminalID] ?? "?"
            print("  \(pos)  id=\(c.terminalID) '\(name)'  image='\(image)'")
        }
    }
}
