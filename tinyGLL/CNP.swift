//
//  CNP.swift
//  tinyGLL
//
//  Created by Johannes Brands on 2026.08.28.
//

import Foundation

// Plain CNP: every call gets a cluster (X, k), and every alternate that goes on a descriptor.
// LazyCNP.swift is the same engine with clusters made only when they can be shared.

nonisolated final class CNP: Parser {

    // MARK: enter and leave

    // Paper: call(L, i, j) — enter a nonterminal (Parser.swift).
    // `occurrence` (a call node of the factored copy) is called at `j` from the cluster `caller`.
    // Descriptors carry on (false).
    override func enter(_ occurrence: GrammarNode, from caller: ParseCluster, at j: Int, need: Need) -> Bool {
        let returnEdge = ReturnEdge(slot: occurrence, caller: caller, need: need)
        let definition = occurrence.alt!
        let clusterKey = ClusterKey(definition: definition, start: j)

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
            cluster.returns.insert(returnEdge)
            addDescriptorsForAlternates(of: cluster, need: need)
        }
        return false
    }

    // Paper: rtn(X, k, j) — leave a definition.
    // X and k are the current cluster's, j is cI; `port` is the END's (Factor.swift).
    override func leave(port: Int) -> Bool {
        if cC.pops.insert(Pop(end: cI, port: port)).inserted {
            for returnEdge in cC.returns {
                resume(returnEdge, start: cU, end: cI, port: port)
            }
        }
        return false
    }
}
