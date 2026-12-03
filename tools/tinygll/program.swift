//
//  program.swift — programs of the small language, for bench/main.swift and bench-generated
//

import Foundation

struct Seeded {
    var state: UInt64
    mutating func next(_ n: Int) -> Int {
        state = state &* 6364136223846793005 &+ 1442695040888963407
        return Int((state >> 33) % UInt64(n))
    }
}

/// A program of the small language (bench/main.swift), of at least `length` characters. With
/// `postfix`, a factor is a primary (n, i or a parenthesised expression) followed by postfix
/// operations: calls `o … c` and member access `x i`, on anything, as in f(x)(y) and a.b(c).d.
/// Without it the programs are exactly those of the saved baselines.
func program(length: Int, seed: UInt64, postfix: Bool = false) -> String {
    var r = Seeded(state: seed)
    func expression(_ depth: Int) -> String {
        var s = term(depth)
        while r.next(3) == 0 { s += "p" + term(depth) }
        return s
    }
    func term(_ depth: Int) -> String {
        var s = factor(depth)
        while r.next(4) == 0 { s += "m" + factor(depth) }
        return s
    }
    func factor(_ depth: Int) -> String {
        postfix ? postfixFactor(depth) : plainFactor(depth)
    }
    func postfixFactor(_ depth: Int) -> String {
        var s: String
        switch depth > 3 ? r.next(2) : r.next(3) {
        case 0: s = "n"
        case 1: s = "i"
        default: s = "o" + expression(depth + 1) + "c"
        }
        while r.next(3) == 0 {
            if r.next(2) == 0 {
                var args = ""
                if depth <= 3 && r.next(2) == 0 {
                    args = expression(depth + 1)
                    while r.next(3) == 0 { args += "a" + expression(depth + 1) }
                }
                s += "o" + args + "c"
            } else {
                s += "xi"
            }
        }
        return s
    }
    func plainFactor(_ depth: Int) -> String {
        switch depth > 3 ? r.next(2) : r.next(4) {
        case 0: return "n"
        case 1: return "i"
        case 2:
            var args = ""
            if r.next(2) == 0 {
                args = expression(depth + 1)
                while r.next(3) == 0 { args += "a" + expression(depth + 1) }
            }
            return "io" + args + "c"
        default: return "o" + expression(depth + 1) + "c"
        }
    }
    func statement(_ depth: Int) -> String {
        switch depth > 3 ? 4 + r.next(6) : r.next(10) {
        case 0: return "fo" + expression(0) + "c" + statement(depth + 1) + (r.next(2) == 0 ? "l" + statement(depth + 1) : "")
        case 1: return "wo" + expression(0) + "c" + statement(depth + 1)
        case 2: return "b" + (0..<r.next(4)).map { _ in statement(depth + 1) }.joined() + "d"
        case 3: return "ik" + statement(depth + 1)
        case 4, 5, 6: return expression(0) + "s"
        default: return "ie" + expression(0) + "s"
        }
    }
    var s = ""
    while s.count < length { s += statement(0) }
    return s
}
