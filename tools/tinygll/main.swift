//
//  main.swift — the corpus driver of tools/tinygll/check.sh
//
//  Parses every case of the corpus with one tinyGLL engine (the live one or the frozen
//  reference, compiled with this file) and prints, per input, acceptance, the number of
//  derivations and every yield, so two engines can be compared with `cmp`. The corpus
//  (corpus.swift): the translated ApusApus test grammars plus hand-made ones, each on its own
//  inputs and on every input up to a few characters. On stderr: totals, and inputs where the
//  result differs from ApusApus's pass/fail expectation.
//

import Foundation

let path = CommandLine.arguments.count > 1 ? CommandLine.arguments[1] : "corpus.json"
let cases = try loadCases(path)

var mismatches: [String] = []
var counted = 0, descriptors = 0, clusters = 0
for c in cases {
    for input in caseInputs(c) {
        let p = Engine(syntax: c.grammar, input: input)
        do { try p.run() } catch { print("\(c.label) | grammar error: \(error)"); break }
        let derivations = p.parseAccepted ? DerivationBuilder(parser: p).allDerivations(limit: 200) : []
        let trees = derivations.count
        // The trees themselves, as one number: FNV-1a over their sorted dumps.
        let shape = derivations.map { $0.dump() }.sorted().joined().utf8.reduce(UInt64(1469598103934665603)) { ($0 ^ UInt64($1)) &* 1099511628211 }
        let yields = yieldsText(p.yields)
        print("\(c.label) | \(c.grammar) | \"\(input)\" \(p.parseAccepted) \(trees) #\(shape) \(yields)")
        if c.pass.contains(input) && !p.parseAccepted { mismatches.append("\(c.label): \"\(input)\" should pass") }
        if c.fail.contains(input) && p.parseAccepted { mismatches.append("\(c.label): \"\(input)\" should fail") }
        counted += 1; descriptors += p.unique.count; clusters += p.crf.count
    }
}
var report = "\(cases.count) grammars, \(counted) inputs, \(descriptors) descriptors, \(clusters) clusters\n"
report += "against ApusApus's expectations: \(mismatches.isEmpty ? "all as expected" : "\(mismatches.count) differ")\n"
report += mismatches.map { "  \($0)\n" }.joined()
FileHandle.standardError.write(report.data(using: .utf8)!)
