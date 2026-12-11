import test from "node:test";
import assert from "node:assert/strict";
import "../src/core.js";
const C = globalThis.TopoAtlasCore;

test("Chinese mathematical search ranks a title above a body mention", () => {
  const entries = [
    {
      id: "HOM-001",
      title: "循环与边界",
      summary: "基础",
      searchText: "这里使用杯积",
    },
    {
      id: "COH-004",
      title: "杯积的定义",
      titleEn: "Cup product",
      tags: ["乘法"],
    },
  ];
  assert.deepEqual(
    C.search(entries, "杯积").map((e) => e.id),
    ["COH-004", "HOM-001"],
  );
  assert.equal(C.search(entries, "cup product")[0].id, "COH-004");
  assert.equal(C.search(entries, "cup 不存在").length, 0);
});
test("Search accepts accented names and readable knowledge IDs", () => {
  const entry = {
    id: "DUA-005",
    title: "Poincaré 对偶",
    titleEn: "Poincaré duality",
  };
  assert.equal(C.scoreEntry(entry, "poincare") > 0, true);
  assert.equal(C.scoreEntry(entry, "dua_005") > 0, true);
});
test("Local graph traversal never cascades beyond the requested hop count", () => {
  const edges = ["AB", "BC", "CD", "DE"].map((s) => ({
    source: s[0],
    target: s[1],
  }));
  for (const list of [edges, [...edges].reverse()]) {
    const local = C.neighborhood(list, "A", 2);
    assert.deepEqual([...local.keys()].sort(), ["A", "B", "C"]);
    assert.equal(local.get("C"), 2);
    assert.equal(local.has("D"), false);
  }
});
test("Local graph supports incoming links and cyclic references safely", () => {
  const edges = [
    { source: "A", target: "B" },
    { source: "B", target: "C" },
    { source: "C", target: "A" },
  ];
  assert.equal(C.neighborhood(edges, "B", 100).size, 3);
  assert.equal(C.neighborhood(edges, "orphan", 1).size, 1);
});
test("Lean dependencies are reversed only for the stated source convention", () => {
  const raw = {
    edge_direction: "dependent-to-dependency",
    nodes: [{ id: "TopoAtlas.result" }, { id: "Nat.add" }],
    edges: [{ source: "TopoAtlas.result", target: "Nat.add", kind: "proof" }],
  };
  const graph = C.proofGraph(raw);
  assert.equal(graph.edges[0].source, "Nat.add");
  assert.equal(graph.edges[0].target, "TopoAtlas.result");
  assert.equal(graph.nodes[1].external, true);
  assert.equal(
    raw.edges[0].source,
    "TopoAtlas.result",
    "raw export must remain unchanged",
  );
});
test("Type and proof references remain distinguishable when visual arrows merge", () => {
  const graph = {
    nodes: [{ id: "A" }, { id: "B" }],
    edges: [
      { source: "A", target: "B", kind: "type" },
      { source: "A", target: "B", kind: "proof" },
    ],
  };
  const view = C.graphView(graph);
  assert.equal(view.edges.length, 1);
  assert.equal(view.rawEdgeCount, 2);
  assert.deepEqual(view.edges[0].kinds, ["type", "proof"]);
  assert.deepEqual(C.graphView(graph, { edgeKind: "proof" }).edges[0].kinds, [
    "proof",
  ]);
});
test("External proof references are opt-in and capped without losing the focus", () => {
  const nodes = [
    { id: "own", external: false },
    ...Array.from({ length: 20 }, (_, i) => ({
      id: `external-${i}`,
      external: true,
    })),
  ];
  const edges = nodes
    .slice(1)
    .map((n) => ({ source: n.id, target: "own", kind: "proof" }));
  assert.equal(C.graphView({ nodes, edges }).nodes.length, 1);
  const view = C.graphView(
    { nodes, edges },
    { focus: "own", includeExternal: true, maxNodes: 5 },
  );
  assert.equal(view.nodes.length, 5);
  assert.equal(view.truncated, true);
  assert.equal(view.nodes[0].id, "own");
});
test("Module filters eliminate dangling arrows and handle an out-of-scope focus", () => {
  const graph = {
    nodes: [
      { id: "A", module: "homology" },
      { id: "B", module: "cohomology" },
    ],
    edges: [{ source: "A", target: "B" }],
  };
  const view = C.graphView(graph, { module: "homology", focus: "B" });
  assert.equal(view.focus, null);
  assert.equal(view.nodes.length, 1);
  assert.equal(view.edges.length, 0);
});
test("Notebook import merges valid records without executing or rewriting note text", () => {
  const current = {
    version: 1,
    bookmarks: ["A"],
    read: [],
    recent: ["A"],
    notes: { A: { text: "原笔记" } },
  };
  const next = C.mergeNotebook(
    current,
    {
      version: 1,
      bookmarks: ["A", "B", "unknown"],
      read: ["B"],
      notes: {
        B: {
          text: "<script>alert(1)</script>\n$H^1$",
          updatedAt: "2026-12-10T12:00:00Z",
        },
      },
    },
    new Set(["A", "B"]),
  );
  assert.deepEqual(next.bookmarks, ["A", "B"]);
  assert.equal(next.notes.B.text, "<script>alert(1)</script>\n$H^1$");
  assert.equal(current.notes.B, undefined);
  assert.equal(current.bookmarks.length, 1);
});
test("Invalid notebook import is rejected before the original data changes", () => {
  const original = {
    version: 1,
    bookmarks: ["A"],
    read: [],
    notes: { A: { text: "keep" } },
  };
  const before = JSON.stringify(original);
  assert.throws(() =>
    C.mergeNotebook(
      original,
      { version: 7, bookmarks: [], read: [], notes: {} },
      new Set(["A"]),
    ),
  );
  assert.equal(JSON.stringify(original), before);
  const next = C.mergeNotebook(
    original,
    {
      version: 1,
      bookmarks: [],
      read: [],
      notes: { A: { text: "x".repeat(30001) } },
    },
    new Set(["A"]),
  );
  assert.equal(next.notes.A.text, "keep");
});
