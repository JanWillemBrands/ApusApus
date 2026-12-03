//
//  Prediction.swift
//  tinyGLL
//
//  FIRST and FOLLOW, and the one-character test GLL makes with them.
//

import Foundation

// At a slot X = α·β the parse can go on with next character t only if
//
//     t ∈ FIRST(β)   or   β can read nothing and t ∈ FOLLOW(X)
//
// The parser asks this — viable(), as in ApusApus — before every step that may fail: choosing an
// alternate, entering a call, taking a branch of a FORK. FOLLOW is global, so a step
// may pass that dies later, but no step that would succeed is stopped: leaving out a step that
// fails the test removes only dead wood. A caller that needs something asks FIRST alone.
//
// As in ApusApus, both sets are kept on every node, here the nodes of the factored copy the engines
// run on (Factor.swift), where a bracket is calls and FORKs and a loop is a cycle:
//
//   node.first   FIRST of the rest of the alternate from this node on, ε in it when that rest can
//                read nothing:
//                  at END                       { ε }
//                  at a terminal t              { t }
//                  at ε, or a DONE              FIRST after it
//                  at a FORK                    FIRST of any of its branches
//                  at a call                    FIRST of what it calls without ε, plus FIRST after it
//                                               when the call can read nothing; as its need allows:
//                                               G¹ adds nothing after it, G⁰ is FIRST after it (if
//                                               G can read nothing at all); a call with ports goes
//                                               on at any port's branch
//
//   node.follow  what can come right after this node:
//                  at END                       FOLLOW of the definition (END links back to it)
//                  at a FORK                    what can follow any of its branches
//                  elsewhere                    FIRST after it without ε, plus what can come after
//                                               the next node when the rest can read nothing
//
// A definition's FIRST is the union of its alternates' first slots. Its FOLLOW collects what can
// come after each of its calls, with $ ∈ FOLLOW(S). So FOLLOW of a definition flows back through
// its alternates by itself, and at a slot whose rest can read nothing, node.follow holds it.
//
// These are the smallest sets closed under the rules, found by applying them to every node until
// nothing changes. (The same rules in Bend: Bend/core/TABLES.bend.)

/// What the parser finds at the end of the input.
nonisolated let endOfInput: Character = "$"

/// The mark in a FIRST set for "can read nothing".
nonisolated let epsilon: Character = "ε"

nonisolated extension Parser {

    func computeFirstAndFollow(start: GrammarNode) {
        start.follow = [endOfInput]
        let (definitions, nodes) = reachable(from: start)
        var changed = true
        while changed {
            changed = false
            for X in definitions {
                var alternate = X.alt
                while let a = alternate {
                    if !a.seq!.first.isSubset(of: X.first) {
                        X.first.formUnion(a.seq!.first)
                        changed = true
                    }
                    alternate = a.alt
                }
            }
            for node in nodes where update(node) { changed = true }
        }
    }

    /// May the parse go on at `slot` with the character at `j`? A caller that needs something
    /// passes `acceptsNothing: false`: then only FIRST counts.
    func viable(_ slot: GrammarNode, at j: Int, acceptsNothing: Bool = true) -> Bool {
        let next = character(at: j)
        if slot.first.contains(next) { return true }
        return acceptsNothing && slot.first.contains(epsilon) && slot.follow.contains(next)
    }

    /// The definitions of the factored copy the parse can reach from `start`, and every node of
    /// theirs it can stand on, once each (a loop is a cycle). Only these count: a definition the
    /// factoring left without callers (a nonterminal substituted away by left recursion, say)
    /// would otherwise put what follows its calls into FOLLOW sets where the parse never goes.
    private func reachable(from start: GrammarNode) -> (definitions: [GrammarNode], nodes: [GrammarNode]) {
        var seen: Set<ObjectIdentifier> = []
        var definitions: [GrammarNode] = []
        var nodes: [GrammarNode] = []
        var todo: [GrammarNode] = []
        func branches(_ node: GrammarNode) {
            var alt = node.alt
            while let a = alt {
                todo.append(a.seq!)
                alt = a.alt
            }
        }
        func enter(_ definition: GrammarNode) {
            guard seen.insert(ObjectIdentifier(definition)).inserted else { return }
            definitions.append(definition)
            branches(definition)
        }
        enter(start)
        while let node = todo.popLast() {
            guard seen.insert(ObjectIdentifier(node)).inserted else { continue }
            nodes.append(node)
            switch node.kind {
            case .END:  break
            case .FORK: branches(node)
            default:
                if node.kind == .N, let called = node.alt { enter(called) }
                todo += node.ports.isEmpty ? [node.seq!] : node.ports
            }
        }
        return (definitions, nodes)
    }

    // FIRST and FOLLOW of one node, from those of the nodes after it, and FOLLOW of what it calls.
    // True if a set grew.
    private func update(_ node: GrammarNode) -> Bool {
        // What can come right after a node that goes on at `next`.
        func after(_ next: GrammarNode) -> Set<Character> {
            var follow = next.first.subtracting([epsilon])
            if next.first.contains(epsilon) { follow.formUnion(next.follow) }
            return follow
        }
        var first: Set<Character> = []
        var follow: Set<Character> = []
        switch node.kind {
        case .END:
            first = [epsilon]
            follow = node.seq!.follow
        case .FORK:
            var alt = node.alt
            while let a = alt {
                first.formUnion(a.seq!.first)
                follow.formUnion(a.seq!.follow)
                alt = a.alt
            }
        case .T:
            first = [node.name]
            follow = after(node.seq!)
        case .N:
            let called = node.alt?.first ?? []
            if node.need != .nothing { first = called.subtracting([epsilon]) }
            for next in node.ports.isEmpty ? [node.seq!] : node.ports {
                if called.contains(epsilon) && node.need != .something { first.formUnion(next.first) }
                follow.formUnion(after(next))
            }
        default:    // ε, DONE
            first = node.seq!.first
            follow = after(node.seq!)
        }
        var grew = first != node.first || follow != node.follow
        node.first = first
        node.follow = follow
        // A call hands on what can come after it to what it calls.
        if node.kind == .N, let called = node.alt, !follow.isSubset(of: called.follow) {
            called.follow.formUnion(follow)
            grew = true
        }
        return grew
    }
}
