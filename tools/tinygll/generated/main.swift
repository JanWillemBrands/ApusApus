//
//  main.swift — the emitter of tools/tinygll/check-generated.sh
//
//  Per case of the corpus (corpus.swift), in its own folder: the generated LazyCNP parser
//  (GenerateLazy.swift), the case's inputs one per line, and what the interpreted LazyCNP gives
//  on them, in the generated parser's --yields format: acceptance and every yield.
//

import Foundation

let cases = try loadCases(CommandLine.arguments[1])
let out = URL(fileURLWithPath: CommandLine.arguments[2])
var written = 0
for (n, c) in cases.enumerated() {
    let generator = LazyCNP(syntax: c.grammar, input: "")
    do { try generator.parseGrammar() } catch { continue }      // grammar errors: nothing to generate
    let folder = out.appending(path: String(format: "%03d", n))
    try FileManager.default.createDirectory(at: folder, withIntermediateDirectories: true)
    guard (try? generateLazy(from: generator, to: folder)) != nil else { continue }
    let inputs = caseInputs(c)
    var expected = ""
    for input in inputs {
        let p = LazyCNP(syntax: c.grammar, input: input)
        try p.run()
        expected += "\"\(input)\" \(p.parseAccepted) \(yieldsText(p.yields))\n"
    }
    try c.grammar.write(to: folder.appending(path: "grammar.txt"), atomically: true, encoding: .utf8)
    try inputs.map { $0 + "\n" }.joined().write(to: folder.appending(path: "inputs.txt"), atomically: true, encoding: .utf8)
    try expected.write(to: folder.appending(path: "expected.txt"), atomically: true, encoding: .utf8)
    written += 1
}
print(written)
