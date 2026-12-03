import Foundation
import Testing
@testable import tinyGLL

/// The small language of tools/tinygll's benchmark in BNF, with + and * left-recursive.
private let smallLanguageBNF = """
S = T S | ε .
T = f o E c T | f o E c T l T | w o E c T | b S d | i k T | E s | i e E s .
E = E p F | F .
F = F m P | P .
P = n | i | i o c | i o E A c | o E c .
A = a E A | ε .
"""

/// The same language with EBNF brackets, as in tools/tinygll's benchmark: the factored copy's
/// FORK graphs and needs, which the BNF version does not exercise.
private let smallLanguageEBNF = """
S = { T } .
T = f o E c T [ l T ] | w o E c T | b { T } d | i k T | E s | i e E s .
E = F { p F } .
F = P { m P } .
P = n | i | i o [ E { a E } ] c | o E c .
"""

private let programs = [(1_000, UInt64(1)), (10_000, UInt64(2)), (10_000, UInt64(3))]
    .map { makeProgram(minimumLength: $0.0, seed: $0.1) }

@Suite("tinyGLL small programming language", .serialized)
struct SmallLanguageTests {

    /// The generated LazyCNP parser (GenerateLazy.swift) must give what the interpreted LazyCNP
    /// gives: acceptance and every yield. tools/tinygll/check-generated.sh checks the same on the
    /// whole corpus; timings are tools/tinygll/bench-generated.sh's.
    @Test("generated LazyCNP gives the interpreter's yields, BNF with left recursion")
    func generatedMatchesInterpreterBNF() throws {
        try generatedMatchesInterpreter(grammar: smallLanguageBNF)
    }

    @Test("generated LazyCNP gives the interpreter's yields, EBNF")
    func generatedMatchesInterpreterEBNF() throws {
        try generatedMatchesInterpreter(grammar: smallLanguageEBNF)
    }

    private func generatedMatchesInterpreter(grammar: String) throws {
        var expected = ""
        for program in programs {
            let parser = LazyCNP(syntax: grammar, input: program)
            try parser.run()
            #expect(parser.parseAccepted)
            expected += "\"\(program)\" \(parser.parseAccepted) \(yieldsText(parser.yields))\n"
        }

        let work = URL(filePath: NSTemporaryDirectory())
            .appending(path: "tinyGLL-generated-test-\(ProcessInfo.processInfo.globallyUniqueString)")
        try FileManager.default.createDirectory(at: work, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: work) }
        let generator = LazyCNP(syntax: grammar, input: "")
        try generator.parseGrammar()
        let source = try generateLazy(from: generator, to: work)
        let binary = work.appending(path: "generated-lazy")
        try #require(runTestTool("/usr/bin/xcrun", ["swiftc", "-Onone", "-o", binary.path, source.path]) != nil)
        let output = try #require(runTestTool(binary.path, ["--yields"], stdin: programs.joined(separator: "\n") + "\n"))
        #expect(output == expected)
    }
}

/// Per node number as written, its spans (i:k:j, sorted), without the trailing empty sets: the
/// format of the generated parser's --yields and of tools/tinygll's corpus driver.
private func yieldsText(_ yields: [Set<BinarySpan>]) -> String {
    let used = (yields.lastIndex { !$0.isEmpty } ?? -1) + 1
    return yields.prefix(used).enumerated().map { "\($0.offset):" + $0.element.sorted().map(\.description).joined(separator: ",") }.joined(separator: " ")
}

private func runTestTool(_ path: String, _ arguments: [String], stdin: String? = nil) -> String? {
    let process = Process()
    process.executableURL = URL(filePath: path)
    process.arguments = arguments
    var environment = ProcessInfo.processInfo.environment
    for key in environment.keys where key.hasPrefix("DYLD_") { environment.removeValue(forKey: key) }
    process.environment = environment
    let pipe = Pipe()
    let errorPipe = Pipe()
    process.standardOutput = pipe
    process.standardError = errorPipe
    let inputPipe = Pipe()
    if stdin != nil { process.standardInput = inputPipe }
    do { try process.run() } catch { return nil }
    if let stdin {
        // Written from another thread: a large input would otherwise fill the pipe while this
        // thread waits, and the child would block writing output nobody reads yet.
        Thread.detachNewThread {
            inputPipe.fileHandleForWriting.write(Data(stdin.utf8))
            try? inputPipe.fileHandleForWriting.close()
        }
    }
    let data = pipe.fileHandleForReading.readDataToEndOfFile()
    let errorData = errorPipe.fileHandleForReading.readDataToEndOfFile()
    process.waitUntilExit()
    guard process.terminationStatus == 0 else {
        let diagnostic = String(decoding: errorData, as: UTF8.self)
        if !diagnostic.isEmpty { print(diagnostic) }
        return nil
    }
    return String(decoding: data, as: UTF8.self)
}

private struct SeededGenerator {
    var state: UInt64

    mutating func next(_ upperBound: Int) -> Int {
        state = state &* 6_364_136_223_846_793_005 &+ 1_442_695_040_888_963_407
        return Int((state >> 33) % UInt64(upperBound))
    }
}

private func makeProgram(minimumLength: Int, seed: UInt64) -> String {
    var random = SeededGenerator(state: seed)

    func expression(_ depth: Int) -> String {
        var result = term(depth)
        while random.next(3) == 0 {
            result += "p" + term(depth)
        }
        return result
    }

    func term(_ depth: Int) -> String {
        var result = factor(depth)
        while random.next(4) == 0 {
            result += "m" + factor(depth)
        }
        return result
    }

    func factor(_ depth: Int) -> String {
        switch depth > 3 ? random.next(2) : random.next(4) {
        case 0:
            return "n"
        case 1:
            return "i"
        case 2:
            var arguments = ""
            if random.next(2) == 0 {
                arguments = expression(depth + 1)
                while random.next(3) == 0 {
                    arguments += "a" + expression(depth + 1)
                }
            }
            return "io" + arguments + "c"
        default:
            return "o" + expression(depth + 1) + "c"
        }
    }

    func statement(_ depth: Int) -> String {
        switch depth > 3 ? 4 + random.next(6) : random.next(10) {
        case 0:
            return "fo" + expression(0) + "c" + statement(depth + 1)
                + (random.next(2) == 0 ? "l" + statement(depth + 1) : "")
        case 1:
            return "wo" + expression(0) + "c" + statement(depth + 1)
        case 2:
            return "b" + (0..<random.next(4)).map { _ in statement(depth + 1) }.joined() + "d"
        case 3:
            return "ik" + statement(depth + 1)
        case 4, 5, 6:
            return expression(0) + "s"
        default:
            return "ie" + expression(0) + "s"
        }
    }

    var program = ""
    while program.count < minimumLength {
        program += statement(0)
    }
    return program
}
