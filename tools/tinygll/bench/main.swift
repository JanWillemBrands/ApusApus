//
//  main.swift — the benchmark of tools/tinygll/bench.sh
//
//  Parses a fixed set of grammars on long inputs with one tinyGLL engine and prints, per case,
//  one tab-separated line: suite, grammar, input length, accepted, descriptors, clusters, return
//  edges, pops, yields, the median of five parse times in milliseconds, and the peak memory of
//  one parse in KB (measured in a fresh process per case: `--memory <case>`). Inputs are fixed or
//  generated with a fixed seed, so two runs, or two engines, see the same inputs.
//

import Foundation

// ======== THE INPUTS ========

/// A small deterministic random source (a linear congruential generator).
// A small language: statements (if/else with the dangling else, while, blocks, labels,
// assignments, expression statements) and expressions with precedence, calls and parentheses.
// Local splits: a statement starting with i (label, assignment or expression), a factor
// starting with i (variable or call), and the dangling else.
let language = """
S = { T } .
T = f o E c T [ l T ] | w o E c T | b { T } d | i k T | E s | i e E s .
E = F { p F } .
F = P { m P } .
P = n | i | i o [ E { a E } ] c | o E c .
"""

// The same language with postfix expressions, as real languages have them: calls and member
// access (x) on any postfix expression. Once as loops and once left-recursive, as grammars
// usually write it: the pair measures what left recursion costs, and what a transformation of
// left recursion into loops could win.
let postfixLoop = """
S = { T } .
T = f o E c T [ l T ] | w o E c T | b { T } d | i k T | E s | i e E s .
E = F { p F } .
F = P { m P } .
P = Q { o [ E { a E } ] c | x i } .
Q = n | i | o E c .
"""
let postfixLeft = """
S = { T } .
T = f o E c T [ l T ] | w o E c T | b { T } d | i k T | E s | i e E s .
E = F { p F } .
F = P { m P } .
P = Q | P o [ E { a E } ] c | P x i .
Q = n | i | o E c .
"""
// The same, left-recursive indirectly, as Swift.apus writes it: a call and a member access are
// nonterminals of their own that begin with the postfix one.
let postfixIndirect = """
S = { T } .
T = f o E c T [ l T ] | w o E c T | b { T } d | i k T | E s | i e E s .
E = F { p F } .
F = P { m P } .
P = Q | C | M .
C = P o [ E { a E } ] c .
M = P x i .
Q = n | i | o E c .
"""

func times(_ s: String, _ n: Int) -> String { String(repeating: s, count: n) }
func list(_ n: Int) -> String { (0..<n).map { _ in "i" }.joined(separator: "p") }

let cases: [(suite: String, grammar: String, input: String)] = {
    var c: [(String, String, String)] = []
    let L1 = "S = T R . R = p T R | ε . T = F U . U = m F U | ε . F = o S c | i ."
    let L2 = "S = E { p E } . E = i | o S c ."
    let M2 = "S = { T } . T = L | X . L = i k X . X = i Y s . Y = { p i } ."
    let M3 = "S = { T } . T = P | Q . P = E x . Q = E y . E = i { p i } ."
    let M4 = "S = { T } . T = A | B . A = i { p i } s . B = i { p i } s ."
    let M5 = "S = { T } . T = a L | a X . L = i k b . X = i Y s . Y = { p i } ."
    for n in [100, 1_000, 10_000] {
        c.append(("L1 expressions (BNF, LL(1))", L1, list(n / 2)))
        c.append(("L2 E { p E }", L2, list(n / 2)))
        c.append(("L3 { a }", "S = { a } .", times("a", n)))
        c.append(("L4 { a | ε } b", "S = { a | ε } b .", times("a", n) + "b"))
        c.append(("L5 { [ a ] b }", "S = { [ a ] b } .", times("abb", n / 3)))
        c.append(("M1 early split, LL(1) tail", "S = A T . A = a | a . T = { b } .", "a" + times("b", n)))
        c.append(("M2 labels vs expressions", M2, (0..<(n / 8)).map { $0 % 5 == 0 ? "ikipipis" : "ipipipis" }.joined()))
        c.append(("M3 two readings share E", M3, (0..<(n / 8)).map { $0 % 2 == 0 ? "ipipipix" : "ipipipiy" }.joined()))
        c.append(("M4 two readings survive", M4, times("ipipipis", n / 8)))
        c.append(("M5 M2 after a shared a", M5, (0..<(n / 8)).map { $0 % 5 == 0 ? "aikbaikb" : "aipipis" }.joined()))
    }
    for n in [20, 40, 80] { c.append(("L6 { a | a a } (ambiguous)", "S = { a | a a } .", times("a", n))) }
    for n in [10, 20, 30] { c.append(("L7 S S S (ambiguous)", "S = b | S S | S S S .", times("b", n))) }
    // The bound (LazyCNP.md, section 4): n clusters call E at one position; without the fast
    // frontier lazy CNP reruns E for each of them.
    let B = "S = a S | Z . Z = W E . W = a W | ε . E = c { d } ."
    for n in [400, 800] { c.append(("B shared E (the bound)", B, times("a", n) + "c" + times("d", n))) }
    // The bound within one path (LazyCNP.md, section 4): S = A A . A = B B . … = ε, k levels.
    // Each call comes back to the same position after reading nothing; without the empty stamp
    // lazy CNP runs 2^(k+1) − 2 calls fast (k = 16: 131,070) where CNP makes 3k + 1 descriptors.
    for k in [8, 16] {
        let names = Array("ABCDEFGHIJKLMNOPQRTUVWXYZ")
        let levels = (0..<(k - 1)).map { "\(names[$0]) = \(names[$0 + 1]) \(names[$0 + 1]) ." }
        c.append(("C empty chain (the bound)", "S = A A . " + levels.joined(separator: " ") + " \(names[k - 1]) = ε .", ""))
    }
    for (n, seed) in [(1_000, UInt64(1)), (10_000, UInt64(2)), (10_000, UInt64(3))] {
        c.append(("P small language", language, program(length: n, seed: seed)))
    }
    for (n, seed) in [(1_000, UInt64(1)), (10_000, UInt64(2))] {
        let input = program(length: n, seed: seed, postfix: true)
        c.append(("Q postfix, loops", postfixLoop, input))
        c.append(("Q postfix, left-recursive", postfixLeft, input))
        c.append(("Q postfix, indirect", postfixIndirect, input))
    }
    return c
}()

// ======== THE RUN ========

/// The process's peak resident size so far, in bytes (macOS reports `ru_maxrss` in bytes).
func peakResident() -> Int {
    var usage = rusage()
    getrusage(RUSAGE_SELF, &usage)
    return Int(usage.ru_maxrss)
}

// `--memory <case>`: parse that one case once, in this fresh process, and print how far the parse
// raised the peak resident size, in bytes. A peak is per process, so each case gets its own.
if CommandLine.arguments.count == 3, CommandLine.arguments[1] == "--memory", let index = Int(CommandLine.arguments[2]) {
    let c = cases[index]
    let p = Engine(syntax: c.grammar, input: c.input)
    try p.parseGrammar()
    let before = peakResident()
    try p.parseInput()
    print(peakResident() - before)
    withExtendedLifetime(p) {}
    exit(0)
}

/// The peak memory of one parse of case `index`, in KB, measured in a fresh process.
func peakKB(ofCase index: Int) -> Int {
    let process = Process()
    process.executableURL = URL(fileURLWithPath: CommandLine.arguments[0])
    process.arguments = ["--memory", "\(index)"]
    let pipe = Pipe()
    process.standardOutput = pipe
    guard (try? process.run()) != nil else { return -1 }
    let output = String(decoding: pipe.fileHandleForReading.readDataToEndOfFile(), as: UTF8.self)
    process.waitUntilExit()
    return (Int(output.trimmingCharacters(in: .whitespacesAndNewlines)) ?? -1024) / 1024
}

print(["suite", "length", "accepted", "descriptors", "clusters", "edges", "pops", "yields", "ms", "peakKB"].joined(separator: "\t"))
for (index, c) in cases.enumerated() {
    var ms: [Double] = []
    var last: Engine!
    for _ in 0..<5 {
        let p = Engine(syntax: c.grammar, input: c.input)
        try p.parseGrammar()
        let t0 = DispatchTime.now().uptimeNanoseconds
        try p.parseInput()
        ms.append(Double(DispatchTime.now().uptimeNanoseconds - t0) / 1_000_000)
        last = p
    }
    let edges = last.crf.values.reduce(0) { $0 + $1.returns.count }
    let pops = last.crf.values.reduce(0) { $0 + $1.pops.count }
    let yields = last.yields.reduce(0) { $0 + $1.count }
    print([c.suite, "\(c.input.count)", "\(last.parseAccepted)", "\(last.unique.count)", "\(last.crf.count)",
           "\(edges)", "\(pops)", "\(yields)", String(format: "%.2f", ms.sorted()[2]), "\(peakKB(ofCase: index))"]
        .joined(separator: "\t"))
}
