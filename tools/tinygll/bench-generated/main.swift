//
//  main.swift — the driver of tools/tinygll/bench-generated.sh
//
//  Times the small language of the benchmark (bench/main.swift), in BNF with + and *
//  left-recursive, three ways: the generated CNP parser (Generate.swift), the generated LazyCNP
//  parser (GenerateLazy.swift), and the interpreted LazyCNP. All optimised; the interpreter's
//  clock leaves out factoring and prediction, which the generated parsers did at generation.
//  Prints, per program, the median of seven runs in milliseconds.
//

import Foundation

let grammar = """
S = T S | ε .
T = f o E c T | f o E c T l T | w o E c T | b S d | i k T | E s | i e E s .
E = E p F | F .
F = F m P | P .
P = n | i | i o c | i o E A c | o E c .
A = a E A | ε .
"""

let programs = [(1_000, UInt64(1)), (10_000, UInt64(2)), (10_000, UInt64(3))]
    .map { program(length: $0.0, seed: $0.1) }
let repetitions = 7
let inputs = programs.flatMap { Array(repeating: $0, count: repetitions) }
let work = URL(fileURLWithPath: CommandLine.arguments[1])

/// Runs a tool and returns its standard output; nil, with its diagnostics, when it fails.
func run(_ path: String, _ arguments: [String]) -> String? {
    let process = Process()
    process.executableURL = URL(fileURLWithPath: path)
    process.arguments = arguments
    let output = Pipe(), errors = Pipe()
    process.standardOutput = output
    process.standardError = errors
    do { try process.run() } catch { return nil }
    let data = output.fileHandleForReading.readDataToEndOfFile()
    let diagnostics = errors.fileHandleForReading.readDataToEndOfFile()
    process.waitUntilExit()
    guard process.terminationStatus == 0 else {
        FileHandle.standardError.write(diagnostics)
        return nil
    }
    return String(decoding: data, as: UTF8.self)
}

/// A generated parser, compiled with -O and timed by its own --time mode (seconds per input).
func generatedTimings(_ source: URL, _ name: String) -> [Double] {
    let binary = work.appending(path: name)
    guard run("/usr/bin/xcrun", ["swiftc", "-O", "-suppress-warnings", "-o", binary.path, source.path]) != nil,
          let output = run(binary.path, ["--time"] + inputs) else { fatalError("\(name) failed") }
    return output.split(separator: "\n").compactMap { Double($0) }
}

func medians(_ seconds: [Double]) -> [Double] {
    stride(from: 0, to: seconds.count, by: repetitions).map { start in
        Array(seconds[start..<start + repetitions]).sorted()[repetitions / 2] * 1000
    }
}

let cnpGenerator = CNP(syntax: grammar, input: "")
try cnpGenerator.parseGrammar()
let cnpFolder = work.appending(path: "cnp")
try FileManager.default.createDirectory(at: cnpFolder, withIntermediateDirectories: true)
let cnp = medians(generatedTimings(try generate(from: cnpGenerator, to: cnpFolder), "generated-cnp"))

let lazyGenerator = LazyCNP(syntax: grammar, input: "")
try lazyGenerator.parseGrammar()
let lazyFolder = work.appending(path: "lazy")
try FileManager.default.createDirectory(at: lazyFolder, withIntermediateDirectories: true)
let lazy = medians(generatedTimings(try generateLazy(from: lazyGenerator, to: lazyFolder), "generated-lazy"))

var interpretedSeconds: [Double] = []
for input in inputs {
    let parser = LazyCNP(syntax: grammar, input: input)
    try parser.parseGrammar()
    try parser.prepareInputGrammar()
    let start = DispatchTime.now().uptimeNanoseconds
    try parser.parsePreparedInput()
    interpretedSeconds.append(Double(DispatchTime.now().uptimeNanoseconds - start) / 1_000_000_000)
    guard parser.parseAccepted else { fatalError("interpreted LazyCNP rejected a program") }
}
let interpreted = medians(interpretedSeconds)

print(["program", "length", "generated CNP ms", "generated LazyCNP ms", "interpreted LazyCNP ms"].joined(separator: "\t"))
for (n, p) in programs.enumerated() {
    print(["P\(n + 1)", "\(p.count)", String(format: "%.2f", cnp[n]), String(format: "%.2f", lazy[n]),
           String(format: "%.2f", interpreted[n])].joined(separator: "\t"))
}
