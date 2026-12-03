//
//  GrammarDiagram.swift
//  tinyGLL
//
//  The GrammarNode graph as a grid — the SwiftUI replacement for the Graphviz ART diagram.
//

import SwiftUI

// MARK: - Layout

/// Grid placement of the GrammarNode graph for one definition and the ones it calls.
///
/// The grid falls straight out of the two link kinds: `.seq` steps down one row, `.alt` steps
/// right one column. Nothing else is needed — no crossing minimisation, no rank solving.
///
/// Advent's Graphviz version had to cache a `Cell` on every GrammarNode and then fabricate
/// invisible nodes joined by invisible `weight=100000000` / `rank=same` edges, purely because
/// Graphviz accepts no coordinates and had to be bullied into a lattice. Assigning coordinates
/// directly needs none of that, and needs nothing stored on the model.
///
/// The grammar as written is a tree per definition, with a bracket's body drawn inline. The
/// factored copy (Factor.swift) is a graph: a FORK's branches may go on at one shared node, and
/// a LOOP is a cycle. So every node is placed once, and a link to a node already placed is a
/// `join`, drawn as an arc. A hidden call goes on at its numbered ports; those real edges are
/// labelled, and each hidden END is associated with the continuation carrying the same port.
///
/// Five link families cannot follow the grid, because they point backwards or sideways to an
/// arbitrary place, and they are the ones drawn as arcs:
///   - `endSeq`    END → the definition whose alternate it closes
///   - `endAlt`    END → the ALT heading its own alternate
///   - `reference` a call → the definition it calls, possibly in another cluster
///   - `join`      a link to a node placed already (shared continuation, loop)
///   - `portMatch` a hidden END → the call continuation selected by its port number
struct ASTLayout {

    /// Blank rows left between stacked clusters.
    static let clusterGap: CGFloat = 1.4

    enum EdgeKind {
        case seq, alt, port        // the grid itself
        case endSeq, endAlt        // END's two back-links
        case reference             // call → its definition
        case join                  // to a node placed already
        case portMatch             // hidden END → matching continuation

        /// Back-links are drawn as arcs bowing clear of the grid, which is what the Graphviz
        /// version was reaching for with `constraint = false`.
        var isBackLink: Bool { self != .seq && self != .alt && self != .port }
    }

    struct Node: Identifiable {
        let id: Int                // GrammarNode.number — already unique per load
        let node: GrammarNode
        let x, y: CGFloat
        let cluster: Int           // the number of the definition it is drawn under
        let incomingPort: Int?     // annotation on a hidden call's continuation

        /// A call whose definition is missing from the grammar.
        var isDangling: Bool { node.isCall && node.alt == nil }
    }

    struct Edge: Identifiable {
        let id: String
        let kind: EdgeKind
        let from, to: CGPoint
    }

    struct Cluster: Identifiable {
        let id: Int
        let title: String
        let origin: CGFloat        // top row in the shared coordinate space
        let columns, rows: CGFloat
        let isFocus: Bool

        /// The box's fill opacity. A node standing on the box re-applies it under its own
        /// fill, so that an opaque node matches the backdrop it hides.
        var tint: Double { isFocus ? 0.08 : 0.04 }
    }

    var nodes: [Node] = []
    var edges: [Edge] = []
    var clusters: [Cluster] = []
    var columns: CGFloat = 1
    var rows: CGFloat = 1

    init(focus: GrammarNode,
         definitions: [GrammarNode],
         title: (GrammarNode) -> String,
         showEndLinks: Bool = false,
         showReferences: Bool = true) {

        let known = Set(definitions.map(\.number))

        // Edges are collected as node numbers and resolved to points afterwards: a back-link
        // can name a node in a cluster that has not been placed yet.
        var positions: [Int: CGPoint] = [:]
        var pending: [(from: Int, to: Int, kind: EdgeKind)] = []
        var called: [GrammarNode] = []
        var originRow: CGFloat = 0

        // Focus first, then each distinct definition it calls, in order of appearance — one
        // hop. A self-call adds no second cluster: its edge simply loops back into the focus.
        var order = [focus]
        var next = 0
        while next < order.count {
            let definition = order[next]
            var maxRow = 0
            var maxCol = 0
            place(definition, cluster: definition.number, row: 0, col: 0, originRow: originRow,
                  maxRow: &maxRow, maxCol: &maxCol, positions: &positions, pending: &pending,
                  called: &called)

            clusters.append(Cluster(id: definition.number,
                                    title: title(definition),
                                    origin: originRow,
                                    columns: CGFloat(maxCol + 1),
                                    rows: CGFloat(maxRow + 1),
                                    isFocus: definition === focus))

            originRow += CGFloat(maxRow + 1) + Self.clusterGap
            columns = max(columns, CGFloat(maxCol + 1))

            if definition === focus {
                for target in called where known.contains(target.number) && !order.contains(where: { $0 === target }) {
                    order.append(target)
                }
            }
            next += 1
        }

        rows = max(originRow - Self.clusterGap, 1)

        for (index, link) in pending.enumerated() {
            switch link.kind {
            case .endSeq, .endAlt: if !showEndLinks { continue }
            case .reference:       if !showReferences { continue }
            case .seq, .alt, .port, .join, .portMatch: break
            }
            // A one-hop view can reference a definition two hops out, which has no position.
            guard let from = positions[link.from], let to = positions[link.to] else { continue }
            edges.append(Edge(id: "\(index)", kind: link.kind, from: from, to: to))
        }

        // END.port and call.ports use the same index but are deliberately not graph pointers to
        // one another. Draw that runtime association without introducing a synthetic node.
        let hiddenClusters = Set(nodes.compactMap { node in
            node.node.isDefinition && node.node.name == "^" ? node.id : nil
        })
        for call in nodes where call.node.isCall && !call.node.ports.isEmpty {
            guard let definition = call.node.alt, hiddenClusters.contains(definition.number) else { continue }
            for end in nodes where end.cluster == definition.number && end.node.kind == .END {
                let port = end.node.port
                guard call.node.ports.indices.contains(port),
                      let from = positions[end.id],
                      let to = positions[call.node.ports[port].number] else { continue }
                edges.append(Edge(id: "port-match-\(call.id)-\(end.id)",
                                  kind: .portMatch,
                                  from: from,
                                  to: to))
            }
        }
    }

    /// Walks one definition, assigning `.seq` down and `.alt` right, each node once.
    ///
    /// `maxCol` is a running allocator rather than `col + 1`, so alternates of different
    /// lengths never land in the same column.
    private mutating func place(_ node: GrammarNode, cluster: Int,
                                row: Int, col: Int, originRow: CGFloat,
                                maxRow: inout Int, maxCol: inout Int,
                                positions: inout [Int: CGPoint],
                                pending: inout [(from: Int, to: Int, kind: EdgeKind)],
                                called: inout [GrammarNode],
                                incomingPort: Int? = nil) {

        let point = CGPoint(x: CGFloat(col), y: originRow + CGFloat(row))
        positions[node.number] = point
        nodes.append(Node(id: node.number, node: node, x: point.x, y: point.y,
                          cluster: cluster, incomingPort: incomingPort))

        // A child placed already is joined, not placed again: the factored copy is a graph.
        func visit(_ child: GrammarNode, _ kind: EdgeKind, down: Bool,
                   incomingPort: Int? = nil) {
            if positions[child.number] != nil {
                pending.append((from: node.number, to: child.number, kind: .join))
                return
            }
            let childRow: Int, childCol: Int
            if down {
                childRow = row + 1
                childCol = col
                maxRow = max(maxRow, childRow)
            } else {
                maxCol = max(maxCol + 1, col + 1)
                childRow = row
                childCol = maxCol
            }
            place(child, cluster: cluster, row: childRow, col: childCol, originRow: originRow,
                  maxRow: &maxRow, maxCol: &maxCol, positions: &positions, pending: &pending,
                  called: &called, incomingPort: incomingPort)
            pending.append((from: node.number, to: child.number, kind: kind))
        }

        if let seq = node.seq {
            if node.kind == .END {
                // END.seq is the definition, back at the cluster's origin.
                pending.append((from: node.number, to: seq.number, kind: .endSeq))
            } else {
                visit(seq, .seq, down: true)
            }
        }

        // A hidden call goes on at its ports, one per nonterminal it joins.
        for (index, port) in node.ports.enumerated() {
            visit(port, .port, down: false, incomingPort: index)
        }

        if let alt = node.alt {
            if node.kind == .END {
                // END.alt heads its own alternate — a back-link up its own column.
                pending.append((from: node.number, to: alt.number, kind: .endAlt))
            } else if node.isCall {
                // Recursing here would not terminate; the definition is a cluster of its own.
                pending.append((from: node.number, to: alt.number, kind: .reference))
                called.append(alt)
            } else {
                visit(alt, .alt, down: false)
            }
        }
    }
}

nonisolated extension GrammarNode {
    /// A definition: its `alt` leads to the ALT of its first alternate. Holds in the grammar as
    /// written (named definitions, bracket bodies) and in the factored copy (also hidden ones).
    var isDefinition: Bool { kind == .N && alt?.kind == .ALT }

    /// A call: its `alt` is the definition it calls (none when that is missing).
    var isCall: Bool { kind == .N && !isDefinition }

    /// The factored copy's definitions read as text: `S = i ( k X DONE(L) | Y s DONE(X) )`. A FORK
    /// is a parenthesised choice, a DONE names the nonterminal it ends, a call's need is a
    /// superscript (`¹` must read something, `⁰` must read nothing), a loop back is `↺`, a port's
    /// end `→p` (LazyCNP.md, "Notation").
    var factoredText: String {
        func callName(_ call: GrammarNode) -> String {
            var text = call.name == "(" ? "G\(call.alt?.number ?? 0)" : String(call.name)
            if call.need == .something { text += "¹" }
            if call.need == .nothing { text += "⁰" }
            return text
        }
        func path(_ start: GrammarNode?, seen: Set<Int>) -> String {
            var seen = seen
            var words: [String] = []
            var node = start
            while let n = node {
                if n.kind == .END {
                    if n.port > 0 || n.seq?.name == "^" { words.append("→\(n.port)") }
                    break
                }
                if seen.contains(n.number) { words.append("↺"); break }
                seen.insert(n.number)
                switch n.kind {
                case .T:    words.append(String(n.name)); node = n.seq
                case .EPS:  words.append("ε"); node = n.seq
                case .DONE: words.append("DONE(" + n.origins.map { String($0.name) }.joined(separator: ",") + ")"); node = n.seq
                case .FORK:
                    var branches: [String] = []
                    var alt = n.alt
                    while let a = alt { branches.append(path(a.seq, seen: seen)); alt = a.alt }
                    words.append("( " + branches.joined(separator: " | ") + " )")
                    node = nil
                case .N where !n.ports.isEmpty:
                    let continuations = n.ports.enumerated().map { port, continuation in
                        "\(port)→ " + path(continuation, seen: seen)
                    }
                    words.append("^\(n.alt?.number ?? 0)( " + continuations.joined(separator: " | ") + " )")
                    node = nil
                case .N:    words.append(callName(n)); node = n.seq
                default:    node = n.seq
                }
            }
            return words.isEmpty ? "ε" : words.joined(separator: " ")
        }
        var alternates: [String] = []
        var alt = self.alt
        while let a = alt { alternates.append(path(a.seq, seen: [])); alt = a.alt }
        return alternates.joined(separator: " | ")
    }
}

// MARK: - Diagram

struct GrammarDiagramView: View {

    /// The grammar as written, by nonterminal.
    let written: [Character: GrammarNode]

    /// The factored copy the engines run on (Factor.swift); empty until an input was parsed.
    let factored: [GrammarNode]

    /// BSR yields by GrammarNode.number, for the inspector. Keyed by the nodes as written: a
    /// factored node writes its yields on its origins.
    let yields: [Set<BinarySpan>]

    enum Version: String, CaseIterable, Identifiable {
        case written = "As written"
        case factored = "Factored"
        var id: Self { self }
    }

    @State private var version: Version
    @State private var focus: Int?
    @State private var selection: Int?
    @State private var showEndLinks = false
    @State private var showReferences = true
    @State private var zoom = 1.0

    init(written: [Character: GrammarNode], factored: [GrammarNode], yields: [Set<BinarySpan>],
         version: Version = .written) {
        self.written = written
        self.factored = factored
        self.yields = yields
        _version = State(initialValue: version)
    }

    /// The one font of the canvas: node labels and cluster titles alike.
    static func diagramFont(_ zoom: Double) -> Font { .system(size: 11 * zoom).monospaced() }

    private let cell = CGSize(width: 72, height: 58)
    private let margin: CGFloat = 34

    /// The definitions of the version shown: named ones by name, then (factored) the shared
    /// bracket bodies and hidden definitions in the order Factor.swift made them.
    private var definitions: [GrammarNode] {
        switch version {
        case .written:  return written.keys.sorted().compactMap { written[$0] }
        case .factored: return factored
        }
    }

    /// Falls back to the copy of the focused definition when the version changes, then to the
    /// start symbol, then to the first definition, so the view stays valid when the grammar is
    /// edited under it and the focused definition disappears.
    private var effectiveFocus: GrammarNode? {
        let definitions = definitions
        if let focus {
            if let same = definitions.first(where: { $0.number == focus }) { return same }
            if let copy = definitions.first(where: { $0.origins.contains { $0.number == focus } }) { return copy }
            if let original = factored.first(where: { $0.number == focus })?.origins.first,
               let same = definitions.first(where: { $0 === original }) { return same }
        }
        return definitions.first { $0.name == "S" } ?? definitions.first
    }

    private func title(_ definition: GrammarNode) -> String {
        switch version {
        case .written:  return definition.production
        case .factored: return "\(name(of: definition)) = \(definition.factoredText)"
        }
    }

    /// A named definition by its name; a bracket body `G` and a hidden definition `^` by number.
    private func name(of definition: GrammarNode) -> String {
        switch definition.name {
        case "(": return "G\(definition.number)"
        case "^": return "^\(definition.number)"
        default:  return String(definition.name)
        }
    }

    private var layout: ASTLayout? {
        guard let effectiveFocus else { return nil }
        return ASTLayout(focus: effectiveFocus,
                         definitions: definitions,
                         title: title,
                         showEndLinks: showEndLinks,
                         showReferences: showReferences)
    }

    var body: some View {
        HSplitView {
            sidebar
                .frame(minWidth: 130, idealWidth: 150, maxWidth: 220)
            canvas
            inspector
                .frame(minWidth: 220, idealWidth: 260, maxWidth: 380)
        }
    }

    // MARK: Sidebar

    private var sidebar: some View {
        VStack(alignment: .leading, spacing: 0) {
            Picker("", selection: $version) {
                ForEach(Version.allCases) { Text($0.rawValue).tag($0) }
            }
            .pickerStyle(.segmented)
            .labelsHidden()
            .padding(.horizontal, 10)
            .padding(.top, 10)
            .help("The grammar as written, or the factored copy the engines run on")

            Text(version == .written ? "NONTERMINALS" : "DEFINITIONS")
                .font(.system(size: 10, weight: .semibold))
                .foregroundStyle(.secondary)
                .padding(.horizontal, 10)
                .padding(.top, 10)
                .padding(.bottom, 4)

            List(definitions, id: \.number, selection: Binding(get: { effectiveFocus?.number },
                                                               set: { focus = $0 })) { definition in
                HStack(spacing: 6) {
                    Text(name(of: definition))
                        .font(.system(size: 12, weight: .semibold).monospaced())
                    Text("=")
                        .font(.system(size: 10).monospaced())
                        .foregroundStyle(.secondary)
                    Text(version == .written ? definition.alternatesText : definition.factoredText)
                        .font(.system(size: 10).monospaced())
                        .foregroundStyle(.secondary)
                        .lineLimit(1)
                }
                .tag(definition.number)
            }
            .listStyle(.sidebar)

            Divider()

            VStack(alignment: .leading, spacing: 6) {
                Toggle(isOn: $showReferences) {
                    Label("reference links", systemImage: "arrow.turn.down.right")
                        .font(.system(size: 11))
                }
                Toggle(isOn: $showEndLinks) {
                    Label("END links", systemImage: "arrow.uturn.left")
                        .font(.system(size: 11))
                }
            }
            .toggleStyle(.checkbox)
            .padding(10)
        }
    }

    // MARK: Canvas

    private func canvasPoint(_ x: CGFloat, _ y: CGFloat) -> CGPoint {
        CGPoint(x: margin + (x + 0.5) * cell.width * zoom,
                y: margin + (y + 0.5) * cell.height * zoom)
    }

    private func contentSize(_ layout: ASTLayout) -> CGSize {
        CGSize(width: margin * 2 + layout.columns * cell.width * zoom,
               height: margin * 2 + layout.rows * cell.height * zoom)
    }

    @ViewBuilder
    private var canvas: some View {
        if let layout, !layout.nodes.isEmpty {
            let size = contentSize(layout)
            VStack(spacing: 0) {
                ScrollView([.horizontal, .vertical]) {
                    ZStack(alignment: .topLeading) {
                        Canvas { context, _ in
                            draw(clusters: layout.clusters, in: context)
                            draw(edges: layout.edges, in: context)
                        }
                        .frame(width: size.width, height: size.height)
                        // The badges sit above this layer and carry their own gestures, so a
                        // tap that reaches the canvas is a tap on the background.
                        .contentShape(Rectangle())
                        .onTapGesture(perform: resetDiagram)

                        ForEach(layout.nodes) { node in
                            GrammarNodeBadge(node: node,
                                             isSelected: selection == node.id,
                                             clusterTint: tint(of: node, in: layout),
                                             zoom: zoom,
                                             select: { selection = node.id },
                                             jump: { jump(from: node) })
                                .position(canvasPoint(node.x, node.y))
                        }
                    }
                    .frame(width: size.width, height: size.height)
                }
                // Covers the part of the viewport the content does not reach.
                .background(Color(.textBackgroundColor).onTapGesture(perform: resetDiagram))

                Divider()
                legend
            }
        } else {
            ZStack {
                Color(.textBackgroundColor)
                Text(definitions.isEmpty
                     ? (version == .factored ? "No factored grammar — parse an input first" : "No grammar — parse one first")
                     : "Select a definition")
                    .foregroundStyle(.secondary)
            }
            .frame(minWidth: 380, minHeight: 300)
        }
    }

    /// The fill of the cluster box a node stands on, so the node can reproduce it opaquely.
    private func tint(of node: ASTLayout.Node, in layout: ASTLayout) -> Double {
        layout.clusters.first { $0.id == node.cluster }?.tint ?? 0
    }

    private func draw(clusters: [ASTLayout.Cluster], in context: GraphicsContext) {
        for cluster in clusters {
            let topLeft = canvasPoint(-0.45, cluster.origin - 0.35)
            let bottomRight = canvasPoint(cluster.columns - 0.55, cluster.origin + cluster.rows - 0.65)
            let box = Path(roundedRect: CGRect(x: topLeft.x, y: topLeft.y,
                                               width: bottomRight.x - topLeft.x,
                                               height: bottomRight.y - topLeft.y),
                           cornerRadius: 8)

            context.fill(box, with: .color(.secondary.opacity(cluster.tint)))
            context.stroke(box,
                           with: .color(cluster.isFocus ? .accentColor.opacity(0.5) : .secondary.opacity(0.25)),
                           lineWidth: 1)

            context.draw(Text(cluster.title)
                            .font(Self.diagramFont(zoom))
                            .foregroundStyle(cluster.isFocus ? Color.accentColor : .secondary),
                         at: CGPoint(x: topLeft.x + 6, y: topLeft.y - 8),
                         anchor: .bottomLeading)
        }
    }

    private func draw(edges: [ASTLayout.Edge], in context: GraphicsContext) {
        for edge in edges {
            let start = canvasPoint(edge.from.x, edge.from.y)
            let end = canvasPoint(edge.to.x, edge.to.y)

            var path = Path()
            path.move(to: start)
            if edge.kind.isBackLink {
                // Bow the arc sideways, clear of the column it travels along.
                let bow = max(40, abs(end.y - start.y) * 0.28) * (edge.kind == .endAlt ? -1 : 1)
                path.addQuadCurve(to: end,
                                  control: CGPoint(x: (start.x + end.x) / 2 + bow,
                                                   y: (start.y + end.y) / 2))
            } else {
                path.addLine(to: end)
            }

            context.stroke(path,
                           with: .color(color(for: edge.kind)),
                           style: StrokeStyle(lineWidth: 1,
                                              dash: edge.kind == .portMatch ? [2, 4]
                                                   : edge.kind.isBackLink ? [4, 3] : []))

        }
    }

    /// Same colour assignment the Graphviz version used for these three families.
    private func color(for kind: ASTLayout.EdgeKind) -> Color {
        switch kind {
        case .seq, .alt:        return .secondary.opacity(0.45)
        case .port:             return .purple.opacity(0.75)
        case .endSeq:           return .red.opacity(0.55)
        case .endAlt:           return .green.opacity(0.6)
        case .reference:        return .blue.opacity(0.55)
        case .join:             return .orange.opacity(0.7)
        case .portMatch:        return .purple.opacity(0.6)
        }
    }

    /// One entry per edge colour, labelled short enough to stay on one line.
    private static let legendItems: [(label: String, kind: ASTLayout.EdgeKind)] = [
        ("seq / alt", .seq), ("END → definition", .endSeq), ("END → alternate", .endAlt),
        ("call → definition", .reference), ("port", .port),
        ("matching port", .portMatch), ("join / loop", .join),
    ]

    private var legend: some View {
        HStack(spacing: 14) {
            // Scrolls rather than wraps or widens the canvas when the pane is narrow.
            ScrollView(.horizontal, showsIndicators: false) {
                HStack(spacing: 14) {
                    ForEach(Self.legendItems, id: \.label) { item in
                        HStack(spacing: 4) {
                            RoundedRectangle(cornerRadius: 1).fill(color(for: item.kind)).frame(width: 14, height: 2)
                            Text(item.label)
                                .font(.system(size: 10))
                                .foregroundStyle(.secondary)
                                .lineLimit(1)
                        }
                    }
                }
            }
            ZoomStrip(zoom: $zoom)
        }
        .padding(.horizontal, 10)
        .padding(.vertical, 6)
    }

    /// Clicking the background puts the diagram back to its defaults. The focused
    /// nonterminal is deliberately left alone: it is chosen in the sidebar, or by following a
    /// reference, and a stray click should not navigate away from it.
    private func resetDiagram() {
        selection = nil
        showEndLinks = false
        showReferences = true
        zoom = 1
    }

    /// Double-clicking a call refocuses on its definition — the navigation that replaces
    /// drawing every cross-reference at once.
    private func jump(from node: ASTLayout.Node) {
        guard node.node.isCall, let target = node.node.alt,
              definitions.contains(where: { $0 === target }) else { return }
        focus = target.number
        selection = nil
    }

    // MARK: Inspector

    private var selectedNode: ASTLayout.Node? {
        guard let selection, let layout else { return nil }
        return layout.nodes.first { $0.id == selection }
    }

    @ViewBuilder
    private var inspector: some View {
        ScrollView {
            VStack(alignment: .leading, spacing: 14) {
                if let selected = selectedNode {
                    let node = selected.node

                    InspectorSection("Node") {
                        InspectorRow("symbol", [.ALT, .END, .FORK, .DONE].contains(node.kind)
                                      ? "—" : String(node.name))
                        InspectorRow("kind", "\(node.kind)")
                        InspectorRow("number", "#\(node.number)")
                        InspectorRow("cluster", "#\(selected.cluster)")
                        InspectorRow("grid", "row \(Int(selected.y)), col \(Int(selected.x))")
                        if node.isCall && node.need != .anything {
                            InspectorRow("need", node.need == .something ? "must read something" : "must read nothing")
                        }
                        if !node.ports.isEmpty {
                            InspectorRow("ports", "\(node.ports.count)")
                        }
                        if node.kind == .END && node.port > 0 {
                            InspectorRow("port", "\(node.port)")
                        }
                    }

                    if version == .factored {
                        InspectorSection("Stands for") {
                            if node.origins.isEmpty {
                                Text("no node as written: made by the factoring")
                                    .font(.system(size: 11))
                                    .foregroundStyle(.secondary)
                            } else {
                                ForEach(node.origins, id: \.number) { origin in
                                    Text(verbatim: "#\(origin.number)  \(origin.kind)  \(String(origin.name))")
                                        .font(.system(size: 11).monospaced())
                                        .foregroundStyle(.secondary)
                                }
                            }
                        }
                    }

                    InspectorSection("Links") {
                        InspectorRow("seq", node.seq.map { "#\($0.number)  \($0.kind)" } ?? "none")
                        InspectorRow("alt", node.alt.map { "#\($0.number)  \($0.kind)" } ?? "none")
                        if selected.isDangling {
                            Text("References '\(String(node.name))', which the grammar does not define.")
                                .font(.system(size: 11))
                                .foregroundStyle(.red)
                        }
                    }

                    InspectorSection("BSR yields  (i:k:j)") {
                        // A factored node writes its yields on the nodes as written it stands for.
                        let keys = version == .factored ? node.origins.map(\.number) : [node.number]
                        let spans = Set(keys.filter { yields.indices.contains($0) }.flatMap { yields[$0] }).sorted()
                        if spans.isEmpty {
                            Text("none — this slot yielded nothing in the last parse")
                                .font(.system(size: 11))
                                .foregroundStyle(.secondary)
                        } else {
                            ForEach(spans, id: \.self) { span in
                                Text(span.description)
                                    .font(.system(size: 11).monospaced())
                                    .foregroundStyle(.secondary)
                            }
                        }
                    }
                } else {
                    Text("Select a node")
                        .foregroundStyle(.secondary)
                    Text("Click to inspect. Double-click a call to follow it to its definition.")
                        .font(.system(size: 11))
                        .foregroundStyle(.secondary)
                }
            }
            .frame(maxWidth: .infinity, alignment: .leading)
            .padding(12)
        }
    }
}

// MARK: - Node

private struct GrammarNodeBadge: View {
    let node: ASTLayout.Node
    let isSelected: Bool
    let clusterTint: Double
    let zoom: Double
    let select: () -> Void
    let jump: () -> Void

    var body: some View {
        HStack(spacing: 0) {
            if let port = node.incomingPort {
                Text("\(port)")
                    .padding(.trailing, 3 * zoom)
                badge
            } else {
                badge
                if isHiddenEnd {
                    Text("\(node.node.port)")
                        .padding(.leading, 3 * zoom)
                }
            }
        }
        .font(GrammarDiagramView.diagramFont(zoom))
        .foregroundStyle(node.isDangling ? Color.red : .primary)
            .help(tooltip)
            .onTapGesture(count: 2) { jump() }
            .onTapGesture { select() }
    }

    private var badge: some View {
        Text(label)
            .frame(minWidth: 22 * zoom)
            .padding(.horizontal, 7 * zoom)
            .padding(.vertical, 3 * zoom)
            .diagramBadge(shape,
                          fill: fill,
                          under: .secondary.opacity(clusterTint),
                          stroke: stroke,
                          lineWidth: isSelected ? 2.5 : 1)
    }

    private var isHiddenEnd: Bool {
        node.node.kind == .END && node.node.seq?.name == "^"
    }

    /// ALT, END, FORK and DONE carry punctuation as names, which reads as part of the grammar
    /// rather than as the structural markers they are, so they are labelled by kind instead.
    private var label: String {
        let n = node.node
        switch n.kind {
        case .ALT:  return "ALT"
        case .END:  return "END"
        case .FORK: return "FORK"
        case .DONE: return "DONE"
        case .DO:   return "(…)"
        case .OPT:  return "[…]"
        case .KLN:  return "{…}"
        case .POS:  return "<…>"
        case .N where n.name == "(":
            return n.isDefinition ? "body" : "G\(n.alt?.number ?? 0)" + needMark
        case .N where n.name == "^":
            return n.isDefinition ? "^\(n.number)" : "^\(n.alt?.number ?? 0)"
        case .N:    return String(n.name) + (n.isCall ? needMark : "")
        default:    return String(n.name)
        }
    }

    /// A call's need, as Factor.swift writes it: `¹` must read something, `⁰` nothing.
    private var needMark: String {
        switch node.node.need {
        case .anything: return ""
        case .something:   return "¹"
        case .nothing:      return "⁰"
        }
    }

    /// Structural nodes, drawn with a fainter stroke: the markers, the brackets, and bodies and
    /// hidden definitions, which have no name of their own.
    private var isMarker: Bool {
        let n = node.node
        return [.ALT, .END, .FORK, .DONE, .DO, .OPT, .KLN, .POS].contains(n.kind)
            || (n.isDefinition && (n.name == "(" || n.name == "^"))
    }



    private var shape: AnyShape {
        switch node.node.kind {
        case .N:          return AnyShape(Capsule())
        case .ALT, .END, .FORK, .DONE:  return AnyShape(RoundedRectangle(cornerRadius: 3))
        default:          return AnyShape(RoundedRectangle(cornerRadius: 4))
        }
    }

    private var fill: Color {
        if isSelected { return .accentColor.opacity(0.35) }
        switch node.node.kind {
        case .ALT, .END, .FORK, .DONE: return .secondary.opacity(0.1)
        case .EPS:       return .secondary.opacity(0.12)
        case .N:         return node.node.isDefinition ? .accentColor.opacity(0.16)
                                                       : .blue.opacity(0.12)
        default:         return Color(.controlBackgroundColor)
        }
    }

    private var stroke: Color {
        if isSelected { return .accentColor }
        if node.isDangling { return .red }
        return .secondary.opacity(isMarker ? 0.3 : 0.5)
    }

    private var tooltip: String {
        var text = "#\(node.node.number)  \(node.node.kind)"
        if !isMarker { text += "  \(node.node.name)" }
        if node.node.isDefinition { text += "  (definition)" }
        if node.node.isCall { text += "  (call — double-click to follow)" }
        if node.isDangling { text += "  — undefined" }
        return text
    }
}

#Preview("Grammar") {
    let result = ParseResult.preview()
    GrammarDiagramView(written: result.definitions, factored: result.factored, yields: result.yields)
        .frame(width: 1000, height: 600)
}

#Preview("Grammar — EBNF") {
    let result = ParseResult.preview(grammar: "S = { A | b } [ c ] . A = a | a d .", input: "abac")
    GrammarDiagramView(written: result.definitions, factored: result.factored, yields: result.yields)
        .frame(width: 1000, height: 600)
}

#Preview("Grammar — factored") {
    let result = ParseResult.preview(grammar: "S = { A | b } [ c ] . A = a | a d .", input: "abac")
    GrammarDiagramView(written: result.definitions, factored: result.factored, yields: result.yields,
                       version: .factored)
        .frame(width: 1000, height: 600)
}

#Preview("Grammar — left recursion") {
    let result = ParseResult.preview(grammar: "S = S p T | S m T | T . T = a | b .", input: "apbma")
    GrammarDiagramView(written: result.definitions, factored: result.factored, yields: result.yields,
                       version: .factored)
        .frame(width: 1000, height: 600)
}
