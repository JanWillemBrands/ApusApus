//
//  Factor.swift
//  tinyGLL
//
//  Left factoring as a cover (LazyCNP.md, section 2).
//

import Foundation

// The engines do not run on the grammar as written, but on a factored copy of it, built per
// definition with the two primitives of a cover (LazyCNP.md; Bend/COVER.bend):
//
//   inline     a nonterminal at the start of an alternate is replaced by its alternates, followed by
//              a DONE where it ends:   T = L | X,  L = i k X,  X = i Y s
//                                  ⇒   T = i k X DONE(L) | i Y s DONE(X)
//   abstract   alternates that begin alike share their beginning, up to a FORK where they part
//              (the FORK starts the alternates of the abstracted rest, in the caller's cluster):
//                                  ⇒   T = i FORK( k X DONE(L) | Y s DONE(X) )
//
// So each primitive leaves one marker: abstract a FORK where the rest begins, inline a DONE where
// the inlined nonterminal ends. A DONE writes the yields the call would have written on its return.
//
// Every node of the copy has `origins`: the nodes of the grammar as written that it stands for,
// one for most, several where alternates share a node. A step writes its yield on each origin, with
// the same extents the grammar as written would give it, so the yields, and the trees built from
// them (Derivation.swift), are those of the grammar as written. That needs every inlined
// nonterminal to start where its alternate starts, at cU: so only leading nonterminals are inlined.
//
// After a shared beginning no register holds where a nonterminal starts, so there it is not
// inlined in place. A FORK whose branches begin with different nonterminals whose alternates
// begin alike becomes a hidden call H instead: H's alternates are those nonterminals' alternates,
// inlined and abstracted, each ending at the port of its nonterminal; the call goes on at that
// port's branch. H is an ordinary cluster, shared by all its callers.
//
// Left recursion runs as a loop in the cluster where its definition starts (LazyCNP.md,
// section 2): X = β | X α runs as X = β LOOP, LOOP = FORK( on | DONE(X·) α LOOP ), the classic
// removal of left recursion kept as a cover. Only when X has a base and no α can read nothing
// (a round that reads nothing would run in place for ever); X is inlined elsewhere in this form
// too. Indirect left
// recursion is made direct first: leading nonterminals that lead back to X are substituted, each
// with its DONE (Nijholt 1980, section 5.1).
//
// Rules: a nonterminal already being inlined is not inlined again (left recursion); a definition
// is inlined only when that lets more alternates share their beginning, and only up to
// `inlineLimit` alternates. Brackets are shared when they are written alike: the shared bracket
// calls a shared body, whose nodes stand for the nodes of every body it joins.

nonisolated extension Parser {

    /// The most alternates inlining may give one definition.
    private var inlineLimit: Int { 32 }

    /// One item of an alternate being factored: a symbol as written, or the end of an inlined
    /// occurrence.
    private enum Item {
        case symbol(GrammarNode)
        case done(GrammarNode)
        case port(Int, GrammarNode)     // in a hidden call: the end of this nonterminal, at this port
        case goOn(GrammarNode)          // the list goes on at a node made already: a loop (LazyCNP.md, section 2)
        case leftLoop(GrammarNode)      // the rounds of a left-recursive definition, here (LazyCNP.md, section 2)
    }

    /// Builds the factored copy of the grammar from `start` on; returns the copy of `start`. The
    /// copies of all definitions are left in `factoredDefinitions`.
    func factor(_ start: GrammarNode) -> GrammarNode {
        var copies: [ObjectIdentifier: GrammarNode] = [:]
        for definition in allDefinitions {
            let copy = makeNode(.N, definition.name)
            copy.origins = [definition]
            copies[ObjectIdentifier(definition)] = copy
        }
        func copy(of definition: GrammarNode) -> GrammarNode { copies[ObjectIdentifier(definition)]! }

        // The alternates of a definition as written, as lists of items.
        func alternates(of definition: GrammarNode) -> [[Item]] {
            var result: [[Item]] = []
            var alt = definition.alt
            while let a = alt {
                var items: [Item] = []
                var node = a.seq
                while let n = node, n.kind != .END {
                    items.append(.symbol(n))
                    node = n.seq
                }
                result.append(items)
                alt = a.alt
            }
            return result
        }

        // Which definitions as written can read nothing: the least fixpoint, from ε, [ ] and { }.
        var nullable: Set<ObjectIdentifier> = []
        func readsNothing(_ items: [Item]) -> Bool {
            items.allSatisfy { item in
                guard case .symbol(let node) = item else { return true }     // DONE, ports, loops
                switch node.kind {
                case .T: return false
                case .N, .DO, .POS: return node.alt.map { nullable.contains(ObjectIdentifier($0)) } ?? false
                default: return true                                         // ε, [ ], { }
                }
            }
        }
        var grew = true
        while grew {
            grew = false
            for definition in allDefinitions where !nullable.contains(ObjectIdentifier(definition))
                && alternates(of: definition).contains(where: readsNothing) {
                nullable.insert(ObjectIdentifier(definition))
                grew = true
            }
        }

        // Items with the same key share a node: a terminal or ε by name, a call by its definition, a
        // bracket by its kind and how its body is written. DONEs all share: each origin of a DONE
        // writes the yields of its own occurrence and definition.
        var keys: [ObjectIdentifier: String] = [:]
        func key(_ item: Item) -> String {
            switch item {
            case .symbol(let node):
                switch node.kind {
                case .T, .EPS:
                    return "\(node.kind)\(node.name)"
                case .N:
                    return node.alt.map { "N\($0.number)" } ?? "U\(node.number)"
                default:
                    if let known = keys[ObjectIdentifier(node)] { return known }
                    let body = alternates(of: node.alt!).map { $0.map(key).joined(separator: " ") }
                    let written = "\(node.kind)(" + body.joined(separator: " | ") + ")"
                    keys[ObjectIdentifier(node)] = written
                    return written
                }
            case .done:
                return "D"
            case .port(let number, _):
                return "P\(number)"
            case .goOn(let node):
                return "G\(node.number)"
            case .leftLoop(let definition):
                return "L\(definition.number)"
            }
        }

        // The body a shared bracket calls: the copy of its body, or for brackets written alike with
        // different bodies, one body that stands for all of them.
        var sharedBodies: [[Int]: GrammarNode] = [:]
        var hiddenDefinitions: [GrammarNode] = []
        var hiddenByHeads: [[Int]: GrammarNode?] = [:]      // nil: those nonterminals are not worth joining
        func body(of brackets: [GrammarNode]) -> GrammarNode {
            var bodies: [GrammarNode] = []
            for bracket in brackets where !bodies.contains(where: { $0 === bracket.alt! }) { bodies.append(bracket.alt!) }
            if bodies.count == 1 { return copy(of: bodies[0]) }
            let numbers = bodies.map(\.number)
            if let known = sharedBodies[numbers] { return known }
            let shared = makeNode(.N, "(")
            shared.origins = bodies
            sharedBodies[numbers] = shared
            shared.alt = trie(bodies.flatMap { alternates(of: $0) }, of: shared)
            return shared
        }

        // An alternate with its leading nonterminal inlined, again and again; nil when that would
        // give more than inlineLimit alternates.
        // Direct left recursion, run as a loop in the cluster where the definition starts
        // (LazyCNP.md, section 2):
        //     X = β | X α      runs as      X = β LOOP,   LOOP = FORK( on | DONE(X·) α LOOP )
        // where `on` is the END of X, or, where X is inlined, what follows the inlined X. Every
        // node of a left-recursive chain starts where X starts, at cU, so a round's yields get the
        // extents the grammar as written gives them; the DONE writes what the inner X's return
        // would have written: X's completion and the occurrence of the leading X. Only when X has
        // a base β and no α is nullable, so that every round reads something; otherwise nil, and
        // X is used as written. (Until 2026-12-07: only when α began with a terminal. Swift's
        // postfix chain, `X = X ifConfigSameLine >s< postfixOperator`, never does; LazyCNP.md,
        // section 6.)
        struct LeftRecursion { let bases: [[Item]]; let tails: [[Item]]; let leading: [GrammarNode] }
        var leftRecursions: [ObjectIdentifier: LeftRecursion?] = [:]
        func leftRecursion(of definition: GrammarNode) -> LeftRecursion? {
            if let known = leftRecursions[ObjectIdentifier(definition)] { return known }
            var bases: [[Item]] = [], tails: [[Item]] = [], leading: [GrammarNode] = []
            var eligible = true
            // Indirect left recursion first becomes direct: leading nonterminals that lead back
            // to the definition are substituted by their alternates, with a DONE where each ends
            // (Nijholt, section 5.1, does the same before removing direct left recursion).
            let written = alternates(of: definition)
            let substituted = written.reduce([[Item]]?([])) { result, items in
                guard let result, let more = substituteLeft(items, toward: definition, inlining: []) else { return nil }
                return result + more
            }
            for items in substituted ?? written {
                guard case .symbol(let first)? = items.first, first.kind == .N, first.alt === definition else {
                    bases.append(items)
                    continue
                }
                guard items.count > 1, !readsNothing(Array(items.dropFirst())) else { eligible = false; break }
                leading.append(first)
                tails.append(Array(items.dropFirst()))
            }
            let found = eligible && !bases.isEmpty && !tails.isEmpty
                ? LeftRecursion(bases: bases, tails: tails, leading: leading) : nil
            leftRecursions[ObjectIdentifier(definition)] = .some(found)
            return found
        }

        // Does a leading call of `y`, through the leading calls of its alternates, come back to `x`?
        func leadsBack(_ y: GrammarNode, to x: GrammarNode) -> Bool {
            var seen: Set<ObjectIdentifier> = []
            var open = [y]
            while let d = open.popLast() {
                guard seen.insert(ObjectIdentifier(d)).inserted else { continue }
                for items in alternates(of: d) {
                    guard case .symbol(let first)? = items.first, first.kind == .N, let next = first.alt else { continue }
                    if next === x { return true }
                    open.append(next)
                }
            }
            return false
        }

        // An alternate of `x` with its leading nonterminal substituted, again and again, as long as
        // that nonterminal leads back to `x`; nil when that would give more than inlineLimit.
        func substituteLeft(_ items: [Item], toward x: GrammarNode, inlining: Set<ObjectIdentifier>) -> [[Item]]? {
            guard case .symbol(let first) = items.first, first.kind == .N, let y = first.alt, y !== x,
                  !inlining.contains(ObjectIdentifier(y)), leadsBack(y, to: x) else {
                return [items]
            }
            var result: [[Item]] = []
            for alternate in alternates(of: y) {
                guard let more = substituteLeft(alternate + [.done(first)] + items.dropFirst(), toward: x,
                                                inlining: inlining.union([ObjectIdentifier(y)])) else { return nil }
                result += more
                if result.count > inlineLimit { return nil }
            }
            return result
        }

        // The alternates of a definition as the factored copy runs them: as written, or with left
        // recursion as a loop after the bases.
        func runnable(_ definition: GrammarNode) -> [[Item]] {
            guard let loop = leftRecursion(of: definition) else { return alternates(of: definition) }
            return loop.bases.map { $0 + [.leftLoop(definition)] }
        }

        func inline(_ items: [Item], inlining: Set<ObjectIdentifier>) -> [[Item]]? {
            guard case .symbol(let first) = items.first, first.kind == .N,
                  let definition = first.alt, !inlining.contains(ObjectIdentifier(definition)) else {
                return [items]
            }
            var result: [[Item]] = []
            for alternate in runnable(definition) {
                guard let more = inline(alternate + [.done(first)] + items.dropFirst(),
                                        inlining: inlining.union([ObjectIdentifier(definition)])) else { return nil }
                result += more
                if result.count > inlineLimit { return nil }
            }
            return result
        }

        // What the first items of `lists`, all with one key, become in the copy, going on at `next`.
        // A bracket becomes calls of its body G and FORKs, in its caller's cluster, so a loop is a
        // slot there, and a round one call:
        //     ( X )   call G
        //     [ X ]   FORK( call G¹ | skip )                            both going on at next
        //     { X }   FORK( call G¹ → LOOP | skip ),   LOOP: FORK( call G¹ → LOOP | next )
        //     < X >   FORK( call G⁰ | call G¹ → LOOP )
        // G¹ must read something, G⁰ nothing (Need); skip is an ε standing for the bracket.
        func entry(for lists: [[Item]], then next: GrammarNode) -> GrammarNode {
            var origins: [GrammarNode] = []
            for list in lists {
                switch list[0] {
                case .symbol(let origin), .done(let origin):
                    if !origins.contains(where: { $0 === origin }) { origins.append(origin) }
                case .port:
                    fatalError("a port ends its list: path() makes it an END")
                case .goOn:
                    fatalError("a goOn ends its list: path() goes on at its node")
                case .leftLoop:
                    fatalError("path() makes a left-recursion loop itself")
                }
            }
            func make(_ kind: GrammarNodeKind, _ name: Character, then next: GrammarNode) -> GrammarNode {
                let node = makeNode(kind, name)
                node.origins = origins
                node.seq = next
                return node
            }
            guard case .symbol(let symbol) = lists[0][0], symbol.kind.isBracket else {
                if case .symbol(let symbol) = lists[0][0] {
                    let node = make(symbol.kind, symbol.name, then: next)
                    if let definition = symbol.alt { node.alt = copy(of: definition) }   // a call
                    return node
                }
                return make(.DONE, "]", then: next)
            }
            let group = body(of: origins)
            func call(_ need: Need, then next: GrammarNode) -> GrammarNode {
                let node = make(.N, "(", then: next)
                node.alt = group
                node.need = need
                return node
            }
            func choice(_ fork: GrammarNode, _ branches: [GrammarNode]) -> GrammarNode {
                var last: GrammarNode?
                for branch in branches {
                    let alt = makeNode(.ALT, "[")
                    alt.seq = branch
                    if let last { last.alt = alt } else { fork.alt = alt }
                    last = alt
                }
                return fork
            }
            func loop() -> GrammarNode {
                let fork = makeNode(.FORK, "|")
                return choice(fork, [call(.something, then: fork), next])
            }
            switch symbol.kind {
            case .DO:
                return call(.anything, then: next)
            case .OPT:
                return choice(makeNode(.FORK, "|"), [call(.something, then: next), make(.EPS, "ε", then: next)])
            case .KLN:
                return choice(makeNode(.FORK, "|"), [call(.something, then: loop()), make(.EPS, "ε", then: next)])
            default:
                return choice(makeNode(.FORK, "|"), [call(.nothing, then: next), call(.something, then: loop())])
            }
        }

        // The alternates `lists` share as a trie: groups of lists with the same first item, as an
        // ALT chain. A list that has ended ends at an END of `definition`.
        func trie(_ lists: [[Item]], of definition: GrammarNode) -> GrammarNode {
            var keys: [String] = []
            var groups: [String: [[Item]]] = [:]
            for list in lists {
                let key = list.first.map(key) ?? "END"
                if groups[key] == nil { keys.append(key) }
                groups[key, default: []].append(list)
            }
            var head: GrammarNode?
            var last: GrammarNode?
            for key in keys {
                let alt = makeNode(.ALT, "[")
                alt.seq = path(groups[key]!, of: definition, from: alt)
                if let last { last.alt = alt } else { head = alt }
                last = alt
            }
            return head!
        }

        // Lists that begin alike: one node for their first item, then what follows, a FORK where
        // they part.
        func path(_ lists: [[Item]], of definition: GrammarNode, from alt: GrammarNode) -> GrammarNode {
            guard !lists[0].isEmpty else {
                let end = makeNode(.END, "]")
                end.seq = definition
                end.alt = alt
                end.origins = definition.origins
                return end
            }
            if case .goOn(let node) = lists[0][0] {
                return node
            }
            if case .leftLoop(let x) = lists[0][0], let recursion = leftRecursion(of: x) {
                let loop = makeNode(.FORK, "|")
                let round = makeNode(.ALT, "[")
                let on = makeNode(.ALT, "[")
                loop.alt = round
                round.alt = on
                let rests = lists.map { Array($0.dropFirst()) }
                let restKeys = Set(rests.map { $0.first.map(key) ?? "END" })
                on.seq = restKeys.count == 1 ? path(rests, of: definition, from: on) : fork(rests, of: definition, from: on)
                let done = makeNode(.DONE, "]")
                done.origins = recursion.leading
                round.seq = done
                let rounds = recursion.tails.map { $0 + [.goOn(loop)] }
                let roundKeys = Set(rounds.map { $0.first.map(key) ?? "END" })
                done.seq = roundKeys.count == 1 ? path(rounds, of: definition, from: round) : fork(rounds, of: definition, from: round)
                return loop
            }
            if case .port(let number, let ended) = lists[0][0] {
                let end = makeNode(.END, "]")
                end.seq = definition
                end.alt = alt
                end.port = number
                end.origins = [ended]
                return end
            }
            let rests = lists.map { Array($0.dropFirst()) }
            let keys = Set(rests.map { $0.first.map(key) ?? "END" })
            let next = keys.count == 1 ? path(rests, of: definition, from: alt) : fork(rests, of: definition, from: alt)
            return entry(for: lists, then: next)
        }

        // Where `lists` part: a FORK, with the branches that begin with different nonterminals whose
        // alternates begin alike joined in a hidden call.
        func fork(_ lists: [[Item]], of definition: GrammarNode, from alt: GrammarNode) -> GrammarNode {
            var order: [String] = []
            var groups: [String: [[Item]]] = [:]
            for list in lists {
                let key = list.first.map(key) ?? "END"
                if groups[key] == nil { order.append(key) }
                groups[key, default: []].append(list)
            }
            let heads = order.filter { key in
                if case .symbol(let symbol)? = groups[key]![0].first { symbol.kind == .N && symbol.alt != nil } else { false }
            }
            if heads.count > 1, let call = hiddenCall(heads.map { groups[$0]! }, of: definition, from: alt) {
                let others = order.filter { !heads.contains($0) }.flatMap { groups[$0]! }
                if others.isEmpty { return call }
                let fork = makeNode(.FORK, "|")
                fork.alt = trie(others, of: definition)
                var last = fork.alt!
                while let next = last.alt { last = next }
                let branch = makeNode(.ALT, "[")
                branch.seq = call
                last.alt = branch
                return fork
            }
            let fork = makeNode(.FORK, "|")
            fork.alt = trie(lists, of: definition)
            return fork
        }

        // The hidden call for `groups`, each a group of lists beginning with a call of one
        // nonterminal; nil when their alternates do not begin alike, or inlining is too large.
        func hiddenCall(_ groups: [[[Item]]], of definition: GrammarNode, from alt: GrammarNode) -> GrammarNode? {
            let called = groups.map { group -> GrammarNode in
                guard case .symbol(let head) = group[0][0] else { fatalError("a group begins with a call") }
                return head.alt!
            }
            // The hidden definition depends only on the nonterminals it joins: one per set of them,
            // so a fork inside it that joins the same ones calls it again (recursion, not regress).
            let numbers = called.map(\.number)
            let hidden: GrammarNode
            if let known = hiddenByHeads[numbers] {
                guard let known else { return nil }
                hidden = known
            } else {
                var lists: [[Item]] = []
                var seen: Set<String> = []
                var alike = false
                for (number, head) in called.enumerated() {
                    var mine: [[Item]] = []
                    for alternate in runnable(head) {
                        let ended = alternate + [.port(number, head)]
                        mine += inline(ended, inlining: [ObjectIdentifier(head)]) ?? [ended]
                    }
                    let firsts = Set(mine.compactMap { $0.first.map(key) })
                    if !seen.isDisjoint(with: firsts) { alike = true }
                    seen.formUnion(firsts)
                    lists += mine
                }
                guard alike, lists.count <= inlineLimit else {
                    hiddenByHeads[numbers] = .some(nil)
                    return nil
                }
                hidden = makeNode(.N, "^")
                hiddenByHeads[numbers] = hidden
                hiddenDefinitions.append(hidden)
                hidden.alt = trie(lists, of: hidden)
            }

            let call = makeNode(.N, "^")
            call.alt = hidden
            for group in groups {
                var origins: [GrammarNode] = []
                for list in group {
                    if case .symbol(let occurrence) = list[0], !origins.contains(where: { $0 === occurrence }) {
                        origins.append(occurrence)
                    }
                }
                call.portOrigins.append(origins)
                let rests = group.map { Array($0.dropFirst()) }
                let keys = Set(rests.map { $0.first.map(key) ?? "END" })
                call.ports.append(keys.count == 1 ? path(rests, of: definition, from: alt) : fork(rests, of: definition, from: alt))
            }
            return call
        }

        // The alternates to build a definition's trie from: inlined only where that lets more
        // alternates share their beginning.
        func choose(_ written: [[Item]], of definition: GrammarNode) -> [[Item]] {
            guard written.count > 1 else { return written }
            let inlined = written.reduce([[Item]]()) { result, items in
                guard let more = inline(items, inlining: [ObjectIdentifier(definition)]) else { return result + [items] }
                return result + more
            }
            // Alternates that share their first item with an earlier one.
            func sharing(_ lists: [[Item]]) -> Int { lists.count - Set(lists.compactMap { $0.first.map(key) }).count }
            return inlined.count <= inlineLimit && sharing(inlined) > sharing(written) ? inlined : written
        }

        for definition in allDefinitions {
            copy(of: definition).alt = trie(choose(runnable(definition), of: definition), of: copy(of: definition))
        }

        factoredDefinitions = allDefinitions.map { copy(of: $0) } + sharedBodies.values.sorted { $0.number < $1.number }
            + hiddenDefinitions
        return copy(of: start)
    }
}
