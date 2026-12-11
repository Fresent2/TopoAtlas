/* Pure operations shared by the browser and Node's release checks. No network or DOM. */
(() => {
  "use strict";
  const normalize = (value) =>
    String(value ?? "")
      .toLowerCase()
      .normalize("NFD")
      .replace(/[\u0300-\u036f]/g, "")
      .replace(/[\s_\-]+/g, " ");
  function scoreEntry(entry, query) {
    const tokens = normalize(query).trim().split(/\s+/).filter(Boolean);
    if (!tokens.length) return 1;
    const fields = [
      [normalize(`${entry.id} ${entry.title} ${entry.titleEn}`), 80],
      [normalize((entry.tags || []).join(" ")), 40],
      [normalize(entry.summary), 20],
      [normalize(entry.searchText), 3],
    ];
    let score = 0;
    for (const token of tokens) {
      const match = fields.find(([text]) => text.includes(token));
      if (!match) return 0;
      score += match[1];
    }
    return score;
  }
  function search(entries, query, limit = Infinity) {
    return entries
      .map((entry, index) => ({
        entry,
        index,
        score: scoreEntry(entry, query),
      }))
      .filter((item) => item.score > 0)
      .sort((a, b) => b.score - a.score || a.index - b.index)
      .slice(0, limit)
      .map((item) => item.entry);
  }
  function neighborhood(edges, focus, hops = 2) {
    const adjacency = new Map();
    for (const { source, target } of edges) {
      if (!adjacency.has(source)) adjacency.set(source, new Set());
      if (!adjacency.has(target)) adjacency.set(target, new Set());
      adjacency.get(source).add(target);
      adjacency.get(target).add(source);
    }
    const distance = new Map([[focus, 0]]);
    let frontier = [focus];
    for (let hop = 1; hop <= hops; hop++) {
      const next = [];
      for (const id of frontier)
        for (const adjacent of adjacency.get(id) || []) {
          if (!distance.has(adjacent)) {
            distance.set(adjacent, hop);
            next.push(adjacent);
          }
        }
      frontier = next;
      if (!frontier.length) break;
    }
    return distance;
  }
  function proofGraph(raw) {
    const nodes = (raw.nodes || []).map((item) =>
      typeof item === "string"
        ? { id: item, title: item, external: !item.startsWith("TopoAtlas.") }
        : {
            ...item,
            id: item.id || item.name || item.declaration,
            title:
              item.title ||
              item.label ||
              item.name ||
              item.declaration ||
              item.id,
            external:
              item.external ??
              !(item.id || item.name || "").startsWith("TopoAtlas."),
          },
    );
    const reverse = raw.edge_direction === "dependent-to-dependency";
    const edges = (raw.edges || []).map((edge) => ({
      ...edge,
      source: reverse ? edge.target : edge.source,
      target: reverse ? edge.source : edge.target,
      kind: edge.kind || edge.type || "proof",
    }));
    return {
      nodes,
      edges,
      displayDirection: "dependency-to-dependent",
      sourceDirection: raw.edge_direction || "unspecified",
    };
  }
  function graphView(graph, options = {}) {
    const {
      module = "all",
      focus = null,
      hops = 2,
      includeExternal = false,
      edgeKind = "all",
      maxNodes = 180,
      onlyWithEdges = false,
    } = options;
    let nodes = graph.nodes.filter((node) => includeExternal || !node.external);
    const nodesById = new Map(nodes.map(node => [node.id, node]));
    const allIds = new Set(nodesById.keys());
    let edges = graph.edges.filter(
      (edge) =>
        allIds.has(edge.source) &&
        allIds.has(edge.target) &&
        (edgeKind === "all" ||
          edge.kind === edgeKind ||
          edge.type === edgeKind),
    );
    if (module !== "all") {
      const seeds = new Set(
        nodes.filter((node) => node.module === module).map((node) => node.id),
      );
      if (includeExternal)
        for (const edge of edges) {
          if (
            seeds.has(edge.target) &&
            nodesById.get(edge.source)?.external
          )
            seeds.add(edge.source);
        }
      nodes = nodes.filter((node) => seeds.has(node.id));
      const ids = new Set(nodes.map((node) => node.id));
      edges = edges.filter(
        (edge) => ids.has(edge.source) && ids.has(edge.target),
      );
    }
    if (onlyWithEdges) {
      const incident = new Set(edges.flatMap(edge => [edge.source, edge.target]));
      nodes = nodes.filter(node => incident.has(node.id) || node.id === focus);
    }
    const validFocus = nodes.some((node) => node.id === focus) ? focus : null;
    const distance = validFocus
      ? neighborhood(edges, validFocus, hops)
      : new Map();
    if (validFocus) nodes = nodes.filter((node) => distance.has(node.id));
    const totalNodes = nodes.length;
    if (nodes.length > maxNodes)
      nodes = [...nodes]
        .sort(
          (a, b) =>
            (distance.get(a.id) ?? 99) - (distance.get(b.id) ?? 99) ||
            Number(a.external) - Number(b.external),
        )
        .slice(0, maxNodes);
    const ids = new Set(nodes.map((node) => node.id));
    edges = edges.filter(
      (edge) => ids.has(edge.source) && ids.has(edge.target),
    );
    // The same constant may occur in both type and proof. Show one arrow and preserve both kinds.
    const unique = new Map();
    for (const edge of edges) {
      const key = `${edge.source}\u0000${edge.target}`;
      if (!unique.has(key)) unique.set(key, { ...edge, kinds: [] });
      const kind = edge.kind || edge.type || "prerequisite";
      const merged = unique.get(key);
      if (!merged.kinds.includes(kind)) merged.kinds.push(kind);
      if (edge.evidence) {
        const records = merged.evidenceItems ??= [];
        if (!records.some(item => item.kind === kind && item.text === edge.evidence))
          records.push({kind, text:edge.evidence});
      }
    }
    return {
      nodes,
      edges: [...unique.values()],
      rawEdgeCount: edges.length,
      totalNodes,
      truncated: totalNodes > nodes.length,
      focus: validFocus,
      distance,
    };
  }
  function mergeNotebook(current, incoming, validIds) {
    if (
      !incoming ||
      incoming.version !== 1 ||
      !Array.isArray(incoming.bookmarks) ||
      !Array.isArray(incoming.read) ||
      !incoming.notes ||
      typeof incoming.notes !== "object" ||
      Array.isArray(incoming.notes)
    )
      throw new TypeError("Unsupported reading record");
    const next = {
      version: 1,
      bookmarks: [],
      read: [],
      notes: { ...current.notes },
      recent: Array.isArray(current.recent) ? [...current.recent] : [],
    };
    for (const key of ["bookmarks", "read"])
      next[key] = [
        ...new Set(
          [...(current[key] || []), ...incoming[key]].filter(
            (id) => typeof id === "string" && validIds.has(id),
          ),
        ),
      ];
    for (const [id, note] of Object.entries(incoming.notes)) {
      if (
        validIds.has(id) &&
        note &&
        typeof note.text === "string" &&
        note.text.length <= 30000
      ) {
        next.notes[id] = {
          text: note.text,
          updatedAt:
            typeof note.updatedAt === "string" &&
            !Number.isNaN(Date.parse(note.updatedAt))
              ? note.updatedAt
              : new Date().toISOString(),
        };
      }
    }
    return next;
  }
  globalThis.TopoAtlasCore = Object.freeze({
    normalize,
    scoreEntry,
    search,
    neighborhood,
    proofGraph,
    graphView,
    mergeNotebook,
  });
})();
