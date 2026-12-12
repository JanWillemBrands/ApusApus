//
//  BinarySubtreeRepresentation.swift
//  ApusApus
//
//  Created by Johannes Brands on 27/04/2025.
//

import Foundation

struct BinarySpan: Hashable, Comparable, CustomStringConvertible {
    let i: CharPosition  // left extent
    let k: CharPosition  // pivot
    let j: CharPosition  // right extent
    var description: String { "\(i):\(k):\(j)" }

    static func < (lhs: BinarySpan, rhs: BinarySpan) -> Bool {
        if lhs.i != rhs.i { return lhs.i < rhs.i }
        if lhs.k != rhs.k { return lhs.k < rhs.k }
        return lhs.j < rhs.j
    }
}

// MARK: - MessageParser BSR Operations

extension MessageParser {

    // Paper: bsrAdd(X ::= α·β, i, k, j) — add BSR element to the yield
    func addYield(L: GrammarNode, i: CharPosition, k: CharPosition, j: CharPosition, site: StaticString = #function) {
        let triple = BinarySpan(i: i, k: k, j: j)
        if yields[L.number].isEmpty { touchedYieldNodes.append(L.number) }
        if yields[L.number].insert(triple).inserted {
            yieldCount += 1
            if yieldStats { recordYield(L, site: site, duplicate: false) }
        } else if yieldStats {
            recordYield(L, site: site, duplicate: true)
        }
    }
}

// MARK: - YieldNavigator
//
// One indexed implementation of "where can this symbol end when it starts here?" over the BSR
// yields. The Oracle's dead-wood walk, the DerivationBuilder and the SwiftSyntax converter each
// had their own copy (TODO.md item 7), with different indexing (the converter still scanned every
// yield of the symbol per query — the quadratic pattern the Oracle lost on 2026-09-26) and one
// semantic drift (the converter lacked the annotated-bracket branch).
//
// A navigator is a SNAPSHOT: it indexes yields lazily, the first time a symbol is asked about, and
// never looks again. Create a fresh one whenever the yields may have changed (the Oracle does, once
// per `pruneUnproductive` pass); the builder and converter run after the Oracle and keep theirs.

final class YieldNavigator {
    private struct NodePos: Hashable { let id: ObjectIdentifier; let from: CharPosition }
    private struct SymbolIndex {
        var endsByI: [CharPosition: Set<CharPosition>] = [:]   // i → { j }
        var endsByK: [CharPosition: Set<CharPosition>] = [:]   // k → { j }
    }

    private let parser: MessageParser
    private var indexes: [Int: SymbolIndex] = [:]
    private var endCache: [NodePos: Set<CharPosition>] = [:]
    private var endGuard: Set<NodePos> = []

    init(parser: MessageParser) {
        self.parser = parser
    }

    private func index(_ sym: GrammarNode) -> SymbolIndex {
        if let cached = indexes[sym.number] { return cached }
        var x = SymbolIndex()
        for y in parser.yield(of: sym) {
            x.endsByI[y.i, default: []].insert(y.j)
            x.endsByK[y.k, default: []].insert(y.j)
        }
        indexes[sym.number] = x
        return x
    }

    /// Ends of `sym`'s yields that START at `from` (`i == from`) — an LHS derivation.
    func ends(of sym: GrammarNode, startingAt from: CharPosition) -> Set<CharPosition> {
        index(sym).endsByI[from] ?? []
    }

    /// Ends of `sym`'s yields whose PIVOT is `from` (`k == from`) — an RHS occurrence / slot.
    func ends(of sym: GrammarNode, pivot from: CharPosition) -> Set<CharPosition> {
        index(sym).endsByK[from] ?? []
    }

    /// End positions reachable from `sym` starting at `from`.
    ///
    /// Memoised per (symbol, position). The recursion guard returns `[]` for a query that is
    /// already on the stack (left-recursive closures); that behaviour is inherited unchanged from
    /// the three implementations this replaces.
    func endPositions(_ sym: GrammarNode, from: CharPosition) -> Set<CharPosition> {
        let key = NodePos(id: ObjectIdentifier(sym), from: from)
        if let cached = endCache[key] { return cached }
        guard endGuard.insert(key).inserted else { return [] }
        defer { endGuard.remove(key) }

        let result: Set<CharPosition>
        switch sym.kind {
        case .T, .TI, .C, .B:
            result = ends(of: sym, pivot: from)
        case .N:
            if sym.isRHS {
                guard let lhs = sym.alt else { return [] }
                result = ends(of: sym, pivot: from).intersection(ends(of: lhs, startingAt: from))
            } else {
                result = ends(of: sym, startingAt: from)
            }
        case .DO, .OPT, .KLN, .POS:
            if sym.disambiguation != nil {
                // ANNOTATED bracket (@longest/@shortest): read its OWN (Oracle-prunable) yields so
                // the extent prune is honoured. A bracket is an RHS occurrence — yields are
                // `(alternate-start, k = bracket-start, j)` — so filter on the pivot.
                result = ends(of: sym, pivot: from)
            } else {
                var positions = Set<CharPosition>()
                if sym.kind == .KLN || sym.kind == .OPT { positions.insert(from) }
                // A `< … >` has no skip, but it ends where it starts when one round can be empty.
                // The rounds below count only rounds that consume input, so that round is added
                // here; without it `S = < "x" | "" >.` had no parse of "" left after the Oracle.
                if sym.kind == .POS, iterationEndPositions(sym, from: from).contains(from) { positions.insert(from) }
                if sym.kind.isClosure {
                    var visited = Set<CharPosition>()
                    var queue = [from]
                    var head = 0
                    while head < queue.count {
                        let pos = queue[head]
                        head += 1
                        guard visited.insert(pos).inserted else { continue }
                        for end in iterationEndPositions(sym, from: pos) where end > pos {
                            positions.insert(end)
                            queue.append(end)
                        }
                    }
                } else {
                    positions.formUnion(iterationEndPositions(sym, from: from))
                }
                result = positions
            }
        case .EPS:
            result = [from]
        default:
            result = []
        }
        endCache[key] = result
        return result
    }

    /// End positions of ONE iteration of `bracket` (one alternate of its body) starting at `from`.
    func iterationEndPositions(_ bracket: GrammarNode, from: CharPosition) -> Set<CharPosition> {
        // A loop is built as `{ ( τ ) }` (`ApusParser.loopRound`): each round is the one round
        // group, whose yields record (loop start, round start, round end). So a round's ends are
        // READ from the group's yields with the round's start as pivot, not re-tiled from the
        // body. An empty round has its yield too, (loop start, s, s).
        if bracket.kind.isClosure, let round = bracket.alt?.seq, round.isLoopRound {
            return ends(of: round, pivot: from)
        }
        var positions = Set<CharPosition>()
        var alt = bracket.alt
        while let a = alt {
            var frontier: Set<CharPosition> = [from]
            var consumedSymbol = false
            for sym in a.bodySymbols where sym.kind != .EPS {
                consumedSymbol = true
                frontier = frontier.reduce(into: Set()) { $0.formUnion(endPositions(sym, from: $1)) }
                if frontier.isEmpty { break }
            }
            positions.formUnion(consumedSymbol ? frontier : [from])
            alt = a.alt
        }
        return positions
    }
}

// MARK: - Yield statistics (`APUS_YIELD_STATS=1`)
//  How many yields does the engine write twice, from where, and on what? Counted per producing
//  function (`addYield`'s caller), the slot's kind, whether the current path was private (fast)
//  or registered, and the slot's grammar site.

nonisolated(unsafe) let yieldStats = ProcessInfo.processInfo.environment["APUS_YIELD_STATS"] == "1"

extension MessageParser {
    func recordYield(_ L: GrammarNode, site: StaticString, duplicate: Bool) {
        guard currentParseRoot === grammar.root else { return }
        let path = cC == nil ? "?" : (cC.privateEdge != nil ? "private" : "registered by \(cC.cause)")
        let key = "\(site) | \(L.kind) | \(path)"
        yieldAttempts[key, default: (0, 0)].new += duplicate ? 0 : 1
        if duplicate {
            yieldAttempts[key, default: (0, 0)].dup += 1
            duplicateYieldNodes[L.number, default: 0] += 1
        }
    }

    func yieldReport(top: Int = 20) -> String {
        var name = [Int: String]()
        var seen = Set<Int>()
        func walk(_ node: GrammarNode?, in owner: String) {
            guard let node, seen.insert(node.number).inserted else { return }
            name[node.number] = node.isLHS ? node.name : "\(owner): \(node.kind) \(node.name)"
            if node.kind != .END { walk(node.seq, in: owner) }
            if !node.isRHS { walk(node.alt, in: node.isLHS ? node.name : owner) }
        }
        for p in grammar.allProductions { walk(p, in: p.name) }
        let new = yieldAttempts.values.reduce(0) { $0 + $1.new }, dup = yieldAttempts.values.reduce(0) { $0 + $1.dup }
        var s = "yields: \(new) new, \(dup) duplicates (\(String(format: "%.1f%%", 100.0 * Double(dup) / Double(max(new + dup, 1)))) of attempts)\n"
        s += "  by producer | slot kind | path (new, duplicates):\n"
        for (k, v) in yieldAttempts.sorted(by: { ($0.value.dup, $0.value.new) > ($1.value.dup, $1.value.new) }) {
            s += "    \(k): \(v.new) new, \(v.dup) dup\n"
        }
        s += "  duplicates by slot:\n"
        for (n, c) in duplicateYieldNodes.sorted(by: { $0.value > $1.value }).prefix(top) { s += "    \(c)  \(name[n] ?? "#\(n)")\n" }
        return s
    }
}
