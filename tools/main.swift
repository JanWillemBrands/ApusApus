import Foundation

let arguments = CommandLine.arguments
guard arguments.count >= 4 else {
    FileHandle.standardError.write(Data("usage: tinyGLLCompare <bend-cnp> <grammar> <input>\n".utf8))
    exit(2)
}

let acceptanceOnly = arguments[1] == "--acceptance-only"
let argumentOffset = acceptanceOnly ? 1 : 0
let cBinary = arguments[1 + argumentOffset]
let grammar = arguments[2 + argumentOffset]
let input = arguments[3 + argumentOffset]
let parser = LazyCNP(syntax: grammar, input: input)
try parser.run()

let process = Process()
process.executableURL = URL(filePath: cBinary)
process.arguments = [grammar, input]
let pipe = Pipe()
process.standardOutput = pipe
process.standardError = pipe
try process.run()
let cOutput = String(decoding: pipe.fileHandleForReading.readDataToEndOfFile(), as: UTF8.self)
process.waitUntilExit()
guard process.terminationStatus == 0 else { exit(1) }

let cFields = cOutput.split(whereSeparator: { $0 == " " || $0 == "\n" })
guard let cAccepted = cFields.first.map(String.init),
      cAccepted == "true" || cAccepted == "false" else { exit(1) }
guard (cAccepted == "true") == parser.parseAccepted else {
    print("FAIL acceptance swift=\(parser.parseAccepted) bend=\(cAccepted)")
    exit(1)
}
if acceptanceOnly {
    print("PASS \(input) -> \(parser.parseAccepted)")
    exit(0)
}

let slotMap = SlotNodeMap(parser: parser)
var cYields = Array(repeating: Set<BinarySpan>(), count: parser.yields.count)
if cAccepted == "true" {
    guard cFields.count >= 2, let count = Int(cFields[1]), count == cFields.count - 2 else { exit(1) }
    for field in cFields.dropFirst(2) {
        let parts = field.split(separator: ":")
        let slotParts = parts[0].split(separator: "/", omittingEmptySubsequences: false)
        guard parts.count == 4, slotParts.count == 2,
              let production = Int(slotParts[0]),
              let path = parsePath(slotParts[1]),
              let node = slotMap.nodeNumber(production: production, path: path),
              let i = Int(parts[1]), let k = Int(parts[2]), let j = Int(parts[3]) else {
            print("FAIL unmapped Bend BSR \(field) available=\(slotMap.debugSlots(production: Int(slotParts[0]) ?? -1))")
            exit(1)
        }
        cYields[node].insert(BinarySpan(i: i, k: k, j: j))
        if let definition = slotMap.completionNode(production: production, path: path) {
            cYields[definition].insert(BinarySpan(i: i, k: i, j: j))
        }
    }
}

// tinyGLL exposes useful partial yields for rejected inputs; Bend's public CLI deliberately
// exposes no BSRs when the parse is rejected. Acceptance is the shared contract in that case.
guard cAccepted == "true" else {
    print("PASS \(input) -> false")
    exit(0)
}

let used = (parser.yields.lastIndex { !$0.isEmpty } ?? -1) + 1
guard Array(parser.yields.prefix(used)) == Array(cYields.prefix(used)) else {
    print("FAIL yields")
    print("swift=\(yieldsText(parser.yields))")
    print("bend=\(yieldsText(cYields))")
    exit(1)
}
print("PASS \(input) -> \(parser.parseAccepted)")

func parsePath(_ text: Substring) -> [Int]? {
    guard !text.isEmpty else { return [] }
    let values = text.split(separator: ",").compactMap { Int($0) }
    return values.count == text.split(separator: ",").count ? values : nil
}

func yieldsText(_ yields: [Set<BinarySpan>]) -> String {
    let used = (yields.lastIndex { !$0.isEmpty } ?? -1) + 1
    return yields.prefix(used).enumerated().map {
        "\($0.offset):" + $0.element.map { "\($0.i):\($0.k):\($0.j)" }.sorted().joined(separator: ",")
    }.joined(separator: " ")
}

struct SlotNodeMap {
    private var nodeBySlot: [String: Int] = [:]
    private var completionBySlot: [String: Int] = [:]

    init(parser: Parser) {
        let definitions = parser.nonTerminalDefinitions.values.sorted { $0.number < $1.number }
        var production = 0
        for definition in definitions {
            var alternate = definition.alt
            while let current = alternate {
                if current.seq != nil {
                    mapSequence(current, production: production, prefix: [], definition: definition.number)
                }
                production += 1
                alternate = current.alt
            }
        }
    }

    func nodeNumber(production: Int, path: [Int]) -> Int? {
        nodeBySlot[key(production: production, path: path)]
    }

    func completionNode(production: Int, path: [Int]) -> Int? {
        completionBySlot[key(production: production, path: path)]
    }

    private mutating func mapSequence(
        _ sequence: GrammarNode,
        production: Int,
        prefix: [Int],
        definition: Int
    ) {
        var item = sequence.seq
        var index = 1
        while let node = item, node.kind != .END {
            let path = prefix + [index]
            nodeBySlot[key(production: production, path: path)] = node.number
            if prefix.isEmpty, node.seq?.kind == .END {
                completionBySlot[key(production: production, path: path)] = definition
            }
            if node.kind.isBracket, let body = node.alt {
                // `node.alt` is the bracket-body sentinel; its `alt` is the first actual
                // alternative. Paths use one-based alternative components, matching Bend's
                // grammar-as-written origin paths.
                var alternate: GrammarNode? = body.alt
                var alternativeIndex = 1
                while let current = alternate {
                    if current.seq != nil {
                        mapSequence(
                            current,
                            production: production,
                            prefix: prefix + [index - 1, alternativeIndex],
                            definition: definition
                        )
                        if alternativeIndex > 0 {
                            // Swift's bracket graph numbers the first body alternative
                            // after its sentinel; Bend's written origin path numbers the
                            // surface alternative from zero. Keep both local spellings.
                            mapSequence(
                                current,
                                production: production,
                                prefix: prefix + [index - 1, alternativeIndex - 1],
                                definition: definition
                            )
                        }
                    }
                    alternativeIndex += 1
                    alternate = current.alt
                }
            }
            index += 1
            item = node.seq
        }
    }

    private func key(production: Int, path: [Int]) -> String {
        "\(production)/" + path.map(String.init).joined(separator: ",")
    }

    func debugSlots(production: Int) -> [String] {
        nodeBySlot.keys.filter { $0.hasPrefix("\(production)/") }.sorted()
    }
}
