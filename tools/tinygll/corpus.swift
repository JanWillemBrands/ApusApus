//
//  corpus.swift — the corpus of tools/tinygll/check.sh and check-generated.sh
//
//  The translated ApusApus test grammars (corpus.json, from translate.py) plus the hand-made
//  grammars below, each with the inputs it is parsed on: its own pass and fail inputs and every
//  input up to a few characters.
//

import Foundation

struct Case: Decodable { let file, label, grammar: String; let pass, fail: [String] }
struct Corpus: Decodable { let cases: [Case] }

// Grammars written for lazy CNP (LazyCNP.md, section 6): brackets, nullable bodies,
// ambiguity, left recursion, nullable cycles, and mostly-LL(1) grammars with local ambiguity.
let handMade = [
    "S = { a } .", "S = { a | ε } b .", "S = [ A ] b . A = a | ε .", "S = < A > . A = a | ε .",
    "S = E { p E } . E = i | o S c .", "S = { a | a a } .", "S = { [ a ] b } .",
    "S = { A B } c . A = a | ε . B = b | ε .", "S = ( a | ε ) [ b ] { c } < d > .",
    "S = T R . R = p T R | ε . T = F U . U = m F U | ε . F = o S c | i .",
    "S = b | S S | S S S .", "S = S a | a | ε .", "S = A A . A = a | ε .", "S = A S | ε . A = ε | a .",
    "S = S { a } | b .", "S = a S b | a b | { c } .", "S = A T . A = a | a . T = { b } .",
    "S = { T } . T = L | X . L = i k X . X = i Y s . Y = { p i } .",
    "S = { T } . T = P | Q . P = E x . Q = E y . E = i { p i } .",
    "S = { T } . T = A | B . A = i { p i } s . B = i { p i } s .",
    // Left recursion as a loop (Factor.swift, LazyCNP.md section 10): two operators, ambiguity,
    // rounds that share a prefix, a nullable base, a loop at a position other than 0, inlined
    // into another definition, inside a bracket, two loops joined at a fork, postfix chains;
    // and definitions that must stay as written (a tail that begins with a nonterminal, a cycle).
    "S = S p T | S m T | T . T = a | b .", "S = S p S | a .", "S = S p a | S p b | a .",
    "S = S a | ε .", "S = a E . E = E p a | a .", "S = X q | X r . X = X p a | a .",
    "S = { X } . X = X p a | a .", "S = A | B . A = A x | y . B = B z | y .",
    "S = P . P = Q | P o c | P x i . Q = i .", "S = S A | a . A = b .", "S = S a | S | b .",
    // Indirect left recursion, substituted first: the Swift shape (calls and member access as
    // nonterminals that begin with the postfix one, beside direct recursion), a binary operator
    // through a helper, two steps; and a unit cycle, which must stay as written.
    "S = P . P = Q | F | M | P x . F = P o c . M = P d i . Q = i .", "S = E . E = T | A . A = E p T . T = a .",
    "S = X a . X = Y | b . Y = Z c . Z = X d | e .", "S = X . X = F | b . F = X .",
].map { Case(file: "hand", label: $0, grammar: $0, pass: [], fail: []) }

/// Every string over `alphabet` up to length `n`, shortest first.
func inputs(_ alphabet: [Character], upTo n: Int) -> [String] {
    var all = [""], layer = [""]
    for _ in 0..<n { layer = layer.flatMap { s in alphabet.map { s + String($0) } }; all += layer }
    return all
}

/// The corpus read from `path`, then the hand-made grammars.
func loadCases(_ path: String) throws -> [Case] {
    try JSONDecoder().decode(Corpus.self, from: Data(contentsOf: URL(fileURLWithPath: path))).cases + handMade
}

/// The inputs a case is parsed on: its own, and every input up to a length that keeps the
/// count manageable for its alphabet.
func caseInputs(_ c: Case) -> [String] {
    let terminals = Array(Set(c.grammar.filter { $0.isLowercase && $0 != "ε" })).sorted()
    let depth = terminals.count <= 2 ? 7 : (terminals.count <= 3 ? 5 : 4)
    return Set(c.pass + c.fail + inputs(terminals, upTo: depth)).sorted()
}

/// What an input left in the yields: per node number, its spans (i:k:j, sorted), without the
/// trailing empty sets of the factored copy's nodes, which never get yields.
func yieldsText(_ yields: [Set<BinarySpan>]) -> String {
    let used = (yields.lastIndex { !$0.isEmpty } ?? -1) + 1
    return yields.prefix(used).enumerated().map { "\($0.offset):" + $0.element.sorted().map(\.description).joined(separator: ",") }.joined(separator: " ")
}
