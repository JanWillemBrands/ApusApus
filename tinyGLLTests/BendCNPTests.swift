import Foundation
import Testing

@Suite("Bend-generated CNP")
struct BendCNPTests {
    @Test("generated CNP accepts a tiny left-recursive grammar")
    func acceptsLeftRecursion() throws {
        let source = URL(filePath: #filePath)
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .appending(path: "BendGenerated/CNP/bend_cnp.c")
        let work = URL(filePath: NSTemporaryDirectory())
            .appending(path: "bend-cnp-test-\(ProcessInfo.processInfo.globallyUniqueString)")
        try FileManager.default.createDirectory(at: work, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: work) }

        let binary = work.appending(path: "bend-cnp")
        try #require(runCompiler("/usr/bin/cc", ["-O0", "-o", binary.path, source.path]) == 0)
        let result = try runParser(binary.path, ["S = a S | ε .", "aaa"])
        try #require(result != nil)
        #expect(result == "true 7 0/2:0:1:3 0/2:1:2:3 0/2:2:3:3 1/1:3:3:3 0/1:2:2:3 0/1:1:1:2 0/1:0:0:1\n")
    }

    private func runParser(_ path: String, _ arguments: [String]) throws -> String? {
        let process = Process()
        process.executableURL = URL(filePath: path)
        process.arguments = arguments
        let output = Pipe()
        process.standardOutput = output
        process.standardError = output
        try process.run()
        let data = output.fileHandleForReading.readDataToEndOfFile()
        process.waitUntilExit()
        guard process.terminationStatus == 0 else { return nil }
        return String(decoding: data, as: UTF8.self)
    }

    private func runCompiler(_ path: String, _ arguments: [String]) -> Int32 {
        let process = Process()
        process.executableURL = URL(filePath: path)
        process.arguments = arguments
        do {
            try process.run()
            process.waitUntilExit()
            return process.terminationStatus
        } catch {
            return -1
        }
    }
}
