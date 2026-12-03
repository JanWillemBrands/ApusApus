//
//  LazyCNP.swift
//  tinyGLL
//
//  Created by Johannes Brands on 2026.08.28.
//

import Foundation

// Lazy CNP (LazyCNP.md): CNP.swift, with a cluster registered only when it can be shared. While
// one alternate fits and no cluster exists, a call runs in place, as in plain recursive descent,
// on a cluster that is not registered; at a split the open calls of the current path are
// registered, and are then the clusters CNP would have made. A path goes fast only beyond the
// frontier, so no call runs fast on two paths, and lazy CNP never does more than about twice
// CNP's work (LazyCNP.md, section 6: the bound).

nonisolated final class LazyCNP: Parser {

    // The highest position at which a cluster was registered: beyond it, none can be found.
    private var watermark = 0               // the start cluster (S, 0)

    // The highest position at which a call ran in fast mode, and its value when the current path
    // started: a path may go fast only beyond it, so no call is run in fast mode by two paths.
    private var frontier = -1
    private var priorFrontier = -1

    // MARK: enter and leave

    // Paper: call(L, i, j) — enter a nonterminal (Parser.swift).
    // `occurrence` (a call node of the factored copy) is called at `j` from the cluster `caller`.
    // Returns true only when fast mode has installed the called cluster in the current registers,
    // so the shared parser loop can continue immediately. False means this invocation has either
    // joined/scheduled general CNP work or found duplicate work, and the current path must stop.
    override func enter(_ occurrence: GrammarNode, from caller: ParseCluster, at j: Int, need: Need) -> Bool {
        let returnEdge = ReturnEdge(slot: occurrence, caller: caller, need: need)
        let definition = occurrence.alt!
        let clusterKey = ClusterKey(definition: definition, start: j)

        // Fast mode: as in plain recursive descent, run the one fitting alternate in place, on a
        // cluster that is not registered, no descriptor. Only when there is no cluster for the
        // call (beyond the watermark none can exist, so the lookup is needed only at or below it),
        // the same call is not already open at j (left recursion needs GLL), and exactly one
        // alternate fits; and only beyond the prior frontier, where no earlier path went fast. An
        // unregistered cluster is used by the current path alone: nothing else refers to it, so it
        // completes at most once, and its pops need no record. A split registers it before a
        // second path can exist.
        let hasCluster = j <= watermark && crf[clusterKey] != nil
        var fitting: FittingAlternates? // kept for the new cluster when the call cannot go fast
        if j > priorFrontier && !hasCluster && !recursiveWithoutConsuming(definition, at: j, above: caller) {
            fitting = fittingAlternates(of: definition, at: j, need: need)
            if let sole = fitting?.first, fitting?.remainder == nil {
                let cluster = ParseCluster(definition, at: j, seeded: need)
                cluster.state = .privatePath(returnEdge)
                frontier = max(frontier, j)
                cC = cluster
                cL = sole
                return true
            }
        }

        registerPath(from: caller)
        if let cluster = crf[clusterKey] {
            guard cluster.returns.insert(returnEdge).inserted else { return false }
            for pop in cluster.pops {
                resume(returnEdge, start: j, end: pop.end, port: pop.port)
            }
            // The first caller that accepts nothing also gets the alternates that only read nothing.
            if need.acceptsEmpty && !cluster.seededEmptyAlternatives {
                cluster.seededEmptyAlternatives = true
                addDescriptorsForAlternates(of: cluster, need: need)
            }
        } else {
            let cluster = ParseCluster(definition, at: j, seeded: need)
            register(cluster)
            watermark = max(watermark, j)
            cluster.returns.insert(returnEdge)
            let alternatives = fitting ?? fittingAlternates(of: definition, at: j, need: need)
            if let slot = alternatives.first {
                addDescriptor(L: slot, cluster: cluster, i: j)
            }
            if let remainder = alternatives.remainder {
                for slot in remainder {
                    addDescriptor(L: slot, cluster: cluster, i: j)
                }
            }
        }
        return false
    }

    // Paper: rtn(X, k, j) — leave a definition.
    // X and k are the current cluster's, j is cI; `port` is the END's (Factor.swift).
    // Returns true only for a direct return from a private cluster: the caller's registers have
    // been restored and the shared loop can continue in place. A registered return records and
    // distributes a pop through descriptors, so it returns false and ends the current path.
    override func leave(port: Int) -> Bool {
        // Fast mode: an unregistered cluster has one caller, so return to it directly.
        if case .privatePath(let edge) = cC.state {
            guard edge.need.accepts(start: cU, end: cI) else { return false }
            addYield(to: edge.slot.returnOrigins(port), i: edge.index, k: cU, j: cI)
            cC = edge.caller
            cL = edge.slot.next(after: port)
            return true
        }

        if cC.pops.insert(Pop(end: cI, port: port)).inserted {
            for returnEdge in cC.returns {
                resume(returnEdge, start: cU, end: cI, port: port)
            }
        }
        return false
    }

    // The open calls of the current path: `cluster` and its callers up to the first registered
    // one. Each has one caller, and they started at growing positions.
    private func recursiveWithoutConsuming(_ definition: GrammarNode, at j: Int, above cluster: ParseCluster) -> Bool {
        var open: ParseCluster? = cluster
        // Input positions never decrease down a path. Once a caller started before j, every caller
        // above it started no later, so none of them can be the recursive call (definition, j).
        while let c = open, !c.isRegistered, c.start == j {
            if c.definition === definition { return true }
            guard case .privatePath(let edge) = c.state else { break }
            open = edge.caller
        }
        return false
    }

    // A split below `cluster`: the general machinery takes over, so the open calls of the current
    // path, `cluster` and its callers up to the first registered one, are registered. All of them,
    // not only the innermost: once a split below it has returned, a call has more than one path,
    // and its completions must be recorded as pops for the callers that join it later.
    private func registerPath(from cluster: ParseCluster) {
        var open: ParseCluster? = cluster
        while let c = open, !c.isRegistered {
            guard case .privatePath(let edge) = c.state else { break }
            open = edge.caller              // read before register() consumes the private edge
            register(c)
            watermark = max(watermark, c.start)
        }
    }

    // A new path may go fast only beyond where earlier paths went fast.
    override func startPath() {
        priorFrontier = frontier
    }

    // A split: the branches that go on by descriptor need the open path registered.
    override func willSplit() {
        registerPath(from: cC)
    }
}
