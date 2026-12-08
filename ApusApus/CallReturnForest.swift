//
//  CallReturnForest.swift
//  ApusApus
//
//  Created by Johannes Brands on 29/04/2025.
//

// "Derivation representation using binary subtree sets"
// https://pure.royalholloway.ac.uk/ws/portalfiles/portal/33174042/Accepted_Manuscript.pdf

// Paper: CRF = Call Return Forest
// Paper: P = contingent return set (pops)
// Paper: cL = current grammar slot, cI = current input index, cU = current cluster index

import OSLog
import Foundation


// Lightweight value type for CRF dictionary keys and return edges.
// Matches the paper's crfNode (L, i).
struct ParsePosition: Hashable, CustomStringConvertible {
    let slot: GrammarNode
    let index: CharPosition

    var description: String { "\(slot).\(index)" }
    var ebnfDot: String { "\(slot.ebnfDot()),\(index)" }
}

// Cluster node in the CRF. Mutable, identity-based.
// Represents clusterNode (X, k) from the paper. The (X, k) label is the `crf`
// dictionary key (a ParsePosition), so it is not duplicated here — what a cluster
// adds over its identity is these two sets.
final class ParseCluster {
    var returns: Set<ParsePosition> = []
    var pops: Set<CharPosition> = []   // Paper: P — contingent returns
}


// MARK: - MessageParser CRF Operations

extension MessageParser {

    // Paper: ntAdd(X, j) — add descriptors for all alternates of a bracket/nonterminal
    func addDescriptorsForAlternates(X: GrammarNode, k: CharPosition, i: CharPosition) {
        // Hot path: a `switch`, not `[…].contains`, so the always-on check allocates nothing.
        let isBracket: Bool
        switch X.kind {
        case .N, .DO, .OPT, .KLN, .POS: isBracket = true
        default: isBracket = false
        }
        checkInvariant(isBracket, "Called \(#function) on a GrammarNode \(X) which is not a bracket")
        // The bracket rule (Bend/EBNF.bend, the needs on rounds `G!` and `G⁰`): a round of
        // `[ ]` or `{ }`, and a later round of `< >`, must read something, so FOLLOW cannot
        // predict it; only FIRST can. Such an empty round is in no parse tree: predicting it
        // only made work for the Oracle's sweep. The round group of a `< >` stays as it was: it
        // is a cluster keyed by the round's start, shared by first and later rounds of
        // different loop instances, so restricting it would depend on which arrived first.
        let mayBeEmpty: Bool
        switch X.kind {
        case .OPT, .KLN: mayBeEmpty = false
        case .POS: mayBeEmpty = k == i
        case .DO: mayBeEmpty = !(X.isLoopRound && X.seq?.seq?.kind == .KLN)
        default: mayBeEmpty = true
        }
        var selected: [GrammarNode] = []
        var current = X.alt
        while let alt = current {
            if viable(slot: alt, bracket: X, mayBeEmpty: mayBeEmpty) {
                addDescriptor(L: alt.seq!, k: k, i: i)
                selected.append(alt)
            }
            current = alt.alt
        }
        if decisionStats { recordDecision(owner: X, position: i, selected: selected) }
        if selected.isEmpty, X.kind == .N {
            recordMismatch(expected: X.first, at: i, slot: X)
        }
    }

    /// A parse predicate's question "does `target` derive a prefix of the rest from `i`?", asked of
    /// the main parse: a call of `target` at `i` with no return edge. If the parse already called it
    /// there, the cluster answers already; otherwise it is created and predicted like any call. Its
    /// pops are the answer (`leave` records a pop whatever the continuations), read by the Oracle
    /// (`LookaheadPredicateRule`, `AssociativityFilterRule`). Its yields are dead wood
    /// unless the parse uses them, and `YieldGraph` removes them.
    func probe(_ target: GrammarNode, at i: CharPosition) {
        let key = ParsePosition(slot: target, index: i)
        guard crf[key] == nil else { return }
        crf[key] = ParseCluster()
        addDescriptorsForAlternates(X: target, k: i, i: i)
    }

    // Paper: call(L, i, j) — `call(_:)`: enter X, a definition (cL.alt for a nonterminal slot) or a
    // bracket (cL itself), from the slot cL (paper §5.3.1, where "L is Y ::= αX·β": the slot with
    // the dot AFTER the called nonterminal). The paper labels both the CRF node and the BSR element
    // with that slot.
    //
    // The return edge here stores the calling node itself — the dot BEFORE — so that one stored
    // node serves both uses on the way back out (see `resume`):
    //   edge.slot        is the yield key   (paper: bsrAdd(L, ...))
    //   edge.slot.seq!   is the paper's L   (paper: dscAdd(L, ...))
    // Storing the paper's L instead would need a backward link to recover the nonterminal
    // for the yield. node ↔ node.seq is a bijection, so this is a relabeling, not a
    // difference — but note that yields are therefore keyed one `.seq` link earlier than
    // the BSR elements in the paper's worked examples.
    func call(_ X: GrammarNode) {
        let returnEdge = ParsePosition(slot: cL, index: cU)
        let clusterKey = ParsePosition(slot: X, index: cI)
        if let existingCluster = crf[clusterKey] {
            if existingCluster.returns.insert(returnEdge).inserted {
                for pop in existingCluster.pops {
                    resume(returnEdge, pivot: cI, at: pop)
                }
            }
        } else {
            let newCluster = ParseCluster()
            crf[clusterKey] = newCluster
            newCluster.returns.insert(returnEdge)
            addDescriptorsForAlternates(X: X, k: cI, i: cI)
        }
    }

    // Paper: rtn(X, k, j) — `leave(_:)`: return from X, the current cluster's definition or bracket.
    func leave(_ X: GrammarNode) {
        let clusterKey = ParsePosition(slot: X, index: cU)
        guard let cluster = crf[clusterKey] else { return }
        guard cluster.pops.insert(cI).inserted else { return }
        for returnEdge in cluster.returns {
            resume(returnEdge, pivot: cU, at: cI)
        }
        if X.kind.isClosure {
            // KLN/POS re-entry: iterate the body from `cI`, returning to the SAME
            // cluster (`k = cU`, the closure's start). One CRF node per closure —
            // the native-EBNF model (GLL Syntax Analysers for EBNF Grammars §4.3:
            // a single GSS node, looped, `pop` offered each iteration). Replaces
            // the old per-iteration cluster + `returns` snapshot, which cost O(N)
            // CRF nodes AND was order-dependent (the snapshot missed return edges
            // that arrived after it). The DerivationBuilder reconstructs iteration
            // boundaries by re-tiling the BODY yields, so it never reads the
            // closure node's own yields — this change is tree-invariant.
            addDescriptorsForAlternates(X: X, k: cU, i: cI)
        }
    }

    // A return along `edge` of a call made at `pivot` that ended at `j`: the caller goes on after
    // the call, if its continuation can start at `j`.
    private func resume(_ edge: ParsePosition, pivot: CharPosition, at j: CharPosition) {
        let continuation = edge.slot.seq!
        if continuationViable(continuation: continuation, at: j) {
            addDescriptor(L: continuation, k: edge.index, i: j)
            addYield(L: edge.slot, i: edge.index, k: pivot, j: j)
        } else {
            recordSuppressedContinuation(continuation, at: j)
            suppressedDescriptorCount += 1
        }
    }
}
