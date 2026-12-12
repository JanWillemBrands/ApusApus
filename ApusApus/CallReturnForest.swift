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


// Lightweight value type for CRF dictionary keys.
// Matches the paper's crfNode (L, i).
struct ParsePosition: Hashable, CustomStringConvertible {
    let slot: GrammarNode
    let index: CharPosition

    var description: String { "\(slot).\(index)" }
    var ebnfDot: String { "\(slot.ebnfDot()),\(index)" }
}

// Cluster node in the CRF: clusterNode (X, k) of the paper, X a definition (LHS nonterminal) or a
// bracket, k where it was called. Mutable, identity-based. The parser carries the current one in
// `cC` (LazyCNP.md, section 12), so a return goes to its caller's cluster without a lookup.
//
// Lazy CNP: a cluster is registered in `crf` only when it can be shared. A call run in place
// (fast mode) gets a PRIVATE cluster: not in `crf`, its one return edge kept here, no pops. Only
// the current path uses it; a split registers it with its whole open path (`registerPath`).
final class ParseCluster {
    let node: GrammarNode               // X: the definition or bracket
    let start: CharPosition             // k
    var returns: Set<ReturnEdge> = []
    var pops: Set<CharPosition> = []    // Paper: P — contingent returns
    var privateEdge: ReturnEdge?        // set while private: the one caller
    var fastPath = 0                    // the path that ran it in fast mode
    var privateEnd: CharPosition = -1   // where its private run completed (not a loop); -1: it did not
    var cause = DescriptorOrigin.seed   // `APUS_DESCRIPTOR_ORIGINS`: what made it registered

    init(_ node: GrammarNode, at start: CharPosition) {
        self.node = node
        self.start = start
    }

    var key: ParsePosition { ParsePosition(slot: node, index: start) }
}

// A return edge: the calling node (the RHS nonterminal or bracket, the dot BEFORE the call; see
// `enter`) and the caller's cluster. The caller's cluster index is the paper's return index.
struct ReturnEdge: Hashable {
    let slot: GrammarNode
    let caller: ParseCluster

    var index: CharPosition { caller.start }

    static func == (lhs: ReturnEdge, rhs: ReturnEdge) -> Bool {
        lhs.slot === rhs.slot && lhs.caller === rhs.caller
    }

    func hash(into hasher: inout Hasher) {
        hasher.combine(slot)
        hasher.combine(ObjectIdentifier(caller))
    }
}


// MARK: - MessageParser CRF Operations

extension MessageParser {

    // The alternates of X (a definition or bracket, called at k) that can start at i.
    func viableAlternates(of X: GrammarNode, k: CharPosition, i: CharPosition) -> [GrammarNode] {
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
                selected.append(alt)
            }
            current = alt.alt
        }
        if selected.count > 1 { selected = secondTokenFilter(selected, at: i) }
        if decisionStats { recordDecision(owner: X, position: i, selected: selected) }
        if selected.isEmpty, X.kind == .N {
            recordMismatch(expected: X.first, at: i, slot: X)
        }
        return selected
    }

    // Paper: ntAdd(X, j) — add descriptors for all alternates of a bracket/nonterminal,
    // X and its index k being the cluster's.
    func addDescriptorsForAlternates(cluster: ParseCluster, i: CharPosition) {
        for alt in viableAlternates(of: cluster.node, k: cluster.start, i: i) {
            addDescriptor(L: alt.seq!, cluster: cluster, i: i)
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
        // The call may be open in place on the current path (a private cluster): then it is the
        // cluster that answers, registered with its path, never a second one at the same key.
        if crf[key] == nil && openOnPath(target, at: i) { registerPath(from: cC) }
        guard crf[key] == nil else { return }
        // A private run of the target here, on any path, already wrote its yields: it was
        // deterministic, so it found every way the target derives a prefix from i.
        if fastOwner[key]?.privateEdge != nil { return }
        let cluster = ParseCluster(target, at: i)
        crf[key] = cluster
        watermark = max(watermark, i)         // a fast call there must find it
        descriptorOrigin = .probe
        cluster.cause = .probe
        addDescriptorsForAlternates(cluster: cluster, i: i)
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
    // True when the call went in place (fast mode): the current path goes on inside it.
    func enter() -> Bool {
        // cL points to the RHS nonterminal node, cL.alt to the LHS nonterminal node
        call(cL.alt!, from: cL)
    }

    // enterBracket — enter a bracket that must be entered (DO, POS)
    // Like enter() but the bracket node IS the "nonterminal" — no indirection through .alt
    func enterBracket(bracket: GrammarNode) -> Bool {
        call(bracket, from: bracket)
    }

    // A call of `node` (a definition or a bracket) at cI from `slot` in the current cluster.
    //
    // Fast mode (LazyCNP.md, sections 3 and 12): as in recursive descent, run the one viable
    // alternate in place, on a private cluster, with no descriptor. Only when there is no cluster
    // for the call (beyond the watermark none can exist), `node` is not already open at cI on the
    // current path (left recursion needs GLL), and only beyond the prior frontier, where no earlier
    // path went fast. A call that already ran fast here on this path and read nothing returns as it
    // did (the empty stamp). Returns true when the path goes on in place.
    private func call(_ node: GrammarNode, from slot: GrammarNode) -> Bool {
        let j = cI
        guard mayGoFast(node, at: j) else {
            if let run = reusable, !node.kind.isClosure { return reuse(run, from: slot) }
            descriptorOrigin = notFastReason
            callGeneral(node, from: slot, chosen: nil)
            return false
        }
        if emptyAt[node.number] == j {
            return returnStamped(slot, at: j)
        }
        let alternatives = viableAlternates(of: node, k: j, i: j)
        switch alternatives.count {
        case 0:
            return false                                // nothing fits here: the path ends
        case 1:
            goPrivate(node, from: slot, into: alternatives[0])
            return true
        default:
            descriptorOrigin = .splitCall
            callGeneral(node, from: slot, chosen: alternatives)
            return false
        }
    }

    // enterOptional — enter `[ ]` or `{ }` (OPT, KLN): skipping it is one more way on.
    func enterOptional(bracket slot: GrammarNode) -> Bool {
        let j = cI
        let bracket = slot              // the bracket is its own calling slot
        var skip = goesOn(slot.seq!, at: j)
        var chosen: [GrammarNode]? = nil
        var entering = DescriptorOrigin.splitOptional
        if mayGoFast(bracket, at: j) {
            var alternatives = viableAlternates(of: bracket, k: j, i: j)
            if skip, !alternatives.isEmpty {
                (skip, alternatives) = secondTokenChoice(skip: slot, alternatives, at: j)
            }
            switch alternatives.count + (skip ? 1 : 0) {
            case 0:
                return false
            case 1:
                if skip {
                    addYield(L: slot, i: cU, k: j, j: j)    // empty bracket BSR
                    cL = slot.seq!
                } else {
                    goPrivate(bracket, from: slot, into: alternatives[0])
                }
                return true
            default:
                chosen = alternatives
            }
        } else {
            entering = notFastReason
            if skip {
                // The GLL path: skipping against entering, by the second token too.
                (skip, chosen) = secondTokenChoice(skip: slot, viableAlternates(of: bracket, k: j, i: j), at: j)
            }
        }
        if skip {
            descriptorOrigin = .optionalSkip
            addDescriptor(L: slot.seq!, cluster: cC, i: j)
            addYield(L: slot, i: cU, k: j, j: j)            // empty bracket BSR
        }
        if let chosen, chosen.isEmpty, skip { return false }   // entering cannot read the next two tokens
        descriptorOrigin = entering
        callGeneral(bracket, from: slot, chosen: chosen)
        return false
    }

    // May a call of `node` at j go fast? No cluster there, not open at j on this path, and not run
    // fast here by another path. A call another path ran fast and that is still private is
    // `reusable`: its run was deterministic, so where it ended (or that it died) holds for any caller.
    // When it may not, `notFastReason` says why (for `APUS_DESCRIPTOR_ORIGINS`).
    private func mayGoFast(_ node: GrammarNode, at j: CharPosition) -> Bool {
        reusable = nil
        if j <= frontier, let run = fastOwner[ParsePosition(slot: node, index: j)], run.fastPath != pathID {
            notFastReason = .blockedByGate
            if descriptorOriginStats { classifyGateBlock(ParsePosition(slot: node, index: j), run) }
            if run.privateEdge != nil { reusable = run }            // never registered
            return false
        }
        if j <= watermark, crf[ParsePosition(slot: node, index: j)] != nil {
            notFastReason = .clusterExists; return false
        }
        if openOnPath(node, at: j) { notFastReason = .recursionInPlace; return false }
        return true
    }

    // Run `alternative` of `node` in place, on a private cluster whose one caller is the current one.
    private func goPrivate(_ node: GrammarNode, from slot: GrammarNode, into alternative: GrammarNode) {
        let cluster = ParseCluster(node, at: cI)
        cluster.privateEdge = ReturnEdge(slot: slot, caller: cC)
        cluster.fastPath = pathID
        frontier = max(frontier, cI)
        fastOwner[cluster.key] = cluster
        cC = cluster
        cU = cI
        cL = alternative.seq!
    }

    // A call by GLL: the caller must be shareable, so its open path is registered first. `chosen`
    // are the viable alternates when already computed.
    private func callGeneral(_ node: GrammarNode, from slot: GrammarNode, chosen: [GrammarNode]?) {
        let j = cI
        registerPath(from: cC)
        let returnEdge = ReturnEdge(slot: slot, caller: cC)
        let clusterKey = ParsePosition(slot: node, index: j)
        if let existingCluster = crf[clusterKey] {
            if existingCluster.returns.insert(returnEdge).inserted {
                descriptorOrigin = .returnJoin
                returnCause = existingCluster.cause
                for pop in existingCluster.pops {
                    resume(returnEdge, start: j, end: pop)
                }
            }
        } else {
            let newCluster = ParseCluster(node, at: j)
            newCluster.cause = descriptorOrigin
            crf[clusterKey] = newCluster
            watermark = max(watermark, j)
            newCluster.returns.insert(returnEdge)
            if let chosen {
                for alt in chosen { addDescriptor(L: alt.seq!, cluster: newCluster, i: j) }
            } else {
                addDescriptorsForAlternates(cluster: newCluster, i: j)
            }
        }
    }

    // One return: the call on `edge`, made at `start`, has read up to `end`. Go on after the call,
    // if what follows can start there.
    private func resume(_ edge: ReturnEdge, start: CharPosition, end: CharPosition) {
        guard goesOn(edge.slot.seq!, at: end) else { return }
        addYield(L: edge.slot, i: edge.index, k: start, j: end)
        addDescriptor(L: edge.slot.seq!, cluster: edge.caller, i: end)
    }

    // The gate of every return, skip and exit: can `continuation` start at j? If not, the
    // suppression is recorded (for error reporting) and counted.
    func goesOn(_ continuation: GrammarNode, at j: CharPosition) -> Bool {
        if continuationViable(continuation: continuation, at: j) { return true }
        recordSuppressedContinuation(continuation, at: j)
        suppressedDescriptorCount += 1
        return false
    }

    // A private cluster returns to its one caller in place, through the same gate as `resume`.
    private func returnPrivately(_ edge: ReturnEdge) -> Bool {
        cC.privateEnd = cI
        guard goesOn(edge.slot.seq!, at: cI) else { return false }
        if cU == cI {
            emptyAt[cC.node.number] = cI
            emptyTouched.append(cC.node.number)
        }
        addYield(L: edge.slot, i: edge.index, k: cU, j: cI)
        cC = edge.caller
        cU = cC.start
        cL = edge.slot.seq!
        return true
    }

    // A call another path ran privately: go on where that run ended, as its return would have, or
    // end here if it died. Nothing is parsed again (LazyCNP.md, section 10).
    private func reuse(_ run: ParseCluster, from slot: GrammarNode) -> Bool {
        let end = run.privateEnd
        guard end >= 0, goesOn(slot.seq!, at: end) else { return false }
        addYield(L: slot, i: cU, k: cI, j: end)
        cI = end
        cL = slot.seq!
        return true
    }

    // A stamped call returns at once, at its own position, as its fast run did on this path.
    private func returnStamped(_ slot: GrammarNode, at j: CharPosition) -> Bool {
        guard goesOn(slot.seq!, at: j) else { return false }
        addYield(L: slot, i: cU, k: j, j: j)
        cL = slot.seq!
        return true
    }

    // Is `node` open at j on the current path? Positions never decrease down a path, so only the
    // private callers that started at j can be it.
    private func openOnPath(_ node: GrammarNode, at j: CharPosition) -> Bool {
        var open: ParseCluster? = cC
        while let c = open, let edge = c.privateEdge, c.start == j {
            if c.node === node { return true }
            open = edge.caller
        }
        return false
    }

    // A split: the open calls of the current path, `cluster` and its callers up to the first
    // registered one, are registered. All of them, not only the innermost: once a split below it
    // has returned, a call has more than one path, and its completions must be recorded as pops for
    // the callers that join it later (LazyCNP.md, the 2026-11-22 bug).
    func registerPath(from cluster: ParseCluster) {
        var open: ParseCluster? = cluster
        while let c = open, let edge = c.privateEdge {
            if descriptorOriginStats { registeredByOrigin[descriptorOrigin.rawValue] += 1 }
            c.cause = descriptorOrigin
            open = edge.caller
            c.privateEdge = nil
            let earlier = crf.updateValue(c, forKey: c.key)
            checkInvariant(earlier == nil, "registerPath: a cluster already exists at \(c.key)")
            c.returns.insert(edge)
            watermark = max(watermark, c.start)
        }
    }

    // Paper: rtn(X, k, j) — `leave(X:)`: return from a nonterminal (the current cluster's).
    // True when a private cluster returned in place. The completion's yield is written once: a
    // private cluster completes once, a registered one once per new pop (two alternates that end
    // alike complete it twice; the pop is the same).
    func leave(X: GrammarNode) -> Bool {
        checkInvariant(cC.node === X, "leave(X:) outside X's cluster: \(X)")
        let cluster = cC!
        if let edge = cluster.privateEdge {
            addYield(L: X, i: cU, k: cU, j: cI)
            return returnPrivately(edge)
        }
        if cluster.pops.insert(cI).inserted {
            addYield(L: X, i: cU, k: cU, j: cI)
            descriptorOrigin = .returnPop
            returnCause = cluster.cause
            for returnEdge in cluster.returns {
                resume(returnEdge, start: cU, end: cI)
            }
        }
        return false
    }

    // leaveBracket — return from a bracket (the current cluster's).
    // Like leave() but also handles KLN/POS re-entry. True when the path goes on in place.
    func leaveBracket(bracket: GrammarNode) -> Bool {
        checkInvariant(cC.node === bracket, "leaveBracket outside the bracket's cluster: \(bracket)")
        let cluster = cC!
        if let edge = cluster.privateEdge {
            guard bracket.kind.isClosure else { return returnPrivately(edge) }
            // A private loop at the end of a round: exit, or another round. Its pops are kept (one
            // caller, so harmless; right if it is registered later), and a round that ends where an
            // earlier one did goes no further, as in GLL.
            guard cluster.pops.insert(cI).inserted else { return false }
            var exit = goesOn(edge.slot.seq!, at: cI)
            var rounds = viableAlternates(of: bracket, k: cU, i: cI)
            if exit, !rounds.isEmpty {
                (exit, rounds) = secondTokenChoice(skip: edge.slot, rounds, at: cI)
            }
            switch rounds.count + (exit ? 1 : 0) {
            case 0:
                return false
            case 1:
                if exit {
                    addYield(L: edge.slot, i: edge.index, k: cU, j: cI)
                    cC = edge.caller
                    cU = cC.start
                    cL = edge.slot.seq!
                } else {
                    cL = rounds[0].seq!
                }
                return true
            default:
                descriptorOrigin = .loopSplit
                registerPath(from: cluster)
                if exit {
                    addYield(L: edge.slot, i: edge.index, k: cU, j: cI)
                    addDescriptor(L: edge.slot.seq!, cluster: edge.caller, i: cI)
                }
                for alt in rounds { addDescriptor(L: alt.seq!, cluster: cluster, i: cI) }
                return false
            }
        }
        guard cluster.pops.insert(cI).inserted else { return false }
        returnCause = cluster.cause
        guard bracket.kind.isClosure else {
            descriptorOrigin = .returnPop
            for returnEdge in cluster.returns { resume(returnEdge, start: cU, end: cI) }
            return false
        }
        // KLN/POS: leave (per caller) or iterate the body from `cI`, returning to the SAME cluster
        // (`k = cU`, the closure's start): one CRF node per closure, looped, its pop offered each
        // round (GLL Syntax Analysers for EBNF Grammars §4.3). The DerivationBuilder re-tiles the
        // BODY yields into rounds, so it never reads the closure node's own. Leaving and another
        // round are chosen by the second token too; each is kept when it fits, all when none does.
        let rounds = viableAlternates(of: bracket, k: cU, i: cI)
        let roundsFit = rounds.filter { secondTokenFits($0, at: cI) }
        let exits = cluster.returns.filter {
            secondTokenFits($0.slot.ll2Skip, slow: !($0.slot.seq?.firstSlow.isEmpty ?? true), at: cI)
        }
        let none = roundsFit.isEmpty && exits.isEmpty
        descriptorOrigin = .loopExit
        for returnEdge in none ? cluster.returns : exits { resume(returnEdge, start: cU, end: cI) }
        descriptorOrigin = .loopRound
        for alt in none ? rounds : roundsFit { addDescriptor(L: alt.seq!, cluster: cluster, i: cI) }
        return false
    }
}

// MARK: - LL(2) prediction (`Grammar.populateLL2`, LazyCNP.md, section 9)

extension MessageParser {
    /// The alternates that one token let through and whose strong LL(2) set allows
    /// a second token here. When none would be left, all are kept: they die as before, and error
    /// reporting stays where it was.
    func secondTokenFilter(_ alternatives: [GrammarNode], at j: CharPosition) -> [GrammarNode] {
        let kept = alternatives.filter { secondTokenFits($0, at: j) }
        return kept.isEmpty ? alternatives : kept
    }

    /// Skipping (or leaving) the bracket `slot` against entering it with `alternatives`: each is kept
    /// when its strong LL(2) set allows the second token here; when none would be, all are kept.
    func secondTokenChoice(skip slot: GrammarNode, _ alternatives: [GrammarNode], at j: CharPosition) -> (Bool, [GrammarNode]) {
        let skipFits = secondTokenFits(slot.ll2Skip, slow: !(slot.seq?.firstSlow.isEmpty ?? true), at: j)
        let fitting = alternatives.filter { secondTokenFits($0, at: j) }
        if !skipFits && fitting.isEmpty { return (true, alternatives) }
        return (skipFits, fitting)
    }

    func secondTokenFits(_ alternative: GrammarNode, at j: CharPosition) -> Bool {
        secondTokenFits(alternative.ll2, slow: !alternative.firstSlow.isEmpty, at: j)
    }

    func secondTokenFits(_ table: LL2Set?, slow: Bool, at j: CharPosition) -> Bool {
        guard let set = table, !set.all, !slow else { return true }   // suppressed trivia: not modelled
        if anyLexes(set.any, at: j) { return true }
        for (t1, seconds) in set.next {
            for m in cachedLex(at: j, terminalID: t1) where anyLexes(seconds, at: m.triviaEnd) {
                return true
            }
        }
        return false
    }
}
