import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { checkGraph, readJson, ROOT } from "../scripts/lib.mjs";
import path from "node:path";
import "../src/core.js";

const core = globalThis.TopoAtlasCore;
const nodes = ["a", "b", "c"].map(id => ({id, module:"homology"}));

test("typed reciprocal comparisons do not introduce a prerequisite cycle", () => {
  const prerequisite = {source:"a", target:"b", type:"prerequisite"};
  const comparison = {source:"b", target:"a", type:"model-comparison"};
  assert.deepEqual(checkGraph({nodes, edges:[prerequisite, comparison]}), []);
  assert.match(checkGraph({nodes, edges:[prerequisite, {...comparison, type:"prerequisite"}]}).join(" "), /cycle/i);
});

test("the torus preserves parallel source evidence and hides unrelated stars on a semantic filter", () => {
  const graph = { nodes, edges:[
    {source:"a", target:"b", type:"prerequisite"},
    {source:"a", target:"b", type:"model-comparison", evidence:"restriction"},
    {source:"a", target:"b", type:"model-comparison", evidence:"extension"},
  ] };
  const all = core.graphView(graph);
  assert.equal(all.nodes.length, 3);
  assert.deepEqual(all.edges[0].kinds, ["prerequisite", "model-comparison"]);
  const scoped = core.graphView(graph, {edgeKind:"model-comparison", onlyWithEdges:true});
  assert.deepEqual(scoped.nodes.map(n => n.id), ["a", "b"]);
  assert.equal(scoped.rawEdgeCount, 2);
  assert.deepEqual(scoped.edges[0].evidenceItems.map(e => e.text), ["restriction", "extension"]);
  const focused = core.graphView(graph, {edgeKind:"model-comparison", onlyWithEdges:true, focus:"c"});
  assert.deepEqual(focused.nodes.map(n => n.id), ["c"]);
});

test("each checked candidate refers to disjoint audited declarations and each open item gives a goal", () => {
  const rows = readJson("reports/acceptance-catalog.json");
  const byName = new Map(readJson("reports/lean-catalog.json").map(d => [d.declaration, d]));
  const used = new Set();
  for (const row of rows) {
    if (row.status === "open") {
      assert.ok(row.target_statement && row.scope && row.obstacle);
      assert.equal(row.compilation, null);
      assert.deepEqual(row.statements, []);
      continue;
    }
    assert.equal(row.compilation.build_exit_code, 0);
    assert.equal(row.compilation.audit_exit_code, 0);
    for (const statement of row.statements) {
      const d = byName.get(statement.declaration);
      assert.equal(used.has(d.declaration), false, d.declaration);
      used.add(d.declaration);
      assert.equal(d.statement, statement.statement);
      assert.equal(d.source_sha256, statement.source_sha256);
      assert.deepEqual(d.axioms, statement.axioms);
    }
  }
});

test("every core closure is reachable in the exported kernel graph with the designated edge kinds", () => {
  const graph = readJson("reports/lean-dependencies.json");
  const local = new Set(graph.nodes.filter(n => !n.external).map(n => n.id));
  const out = new Map();
  for (const edge of graph.edges) {
    if (!out.has(edge.source)) out.set(edge.source, []);
    out.get(edge.source).push(edge);
  }
  for (const row of readJson("reports/core-dependency-closures.json")) {
    for (const key of ["proof_only", "type_and_proof"]) {
      const reached = new Set([row.declaration]), leaves = new Set();
      for (const id of reached) for (const e of out.get(id) || []) {
        if (key === "proof_only" && e.kind !== "proof") continue;
        (local.has(e.target) ? reached : leaves).add(e.target);
      }
      reached.delete(row.declaration);
      assert.deepEqual(new Set(row[key].project), reached, row.declaration);
      assert.deepEqual(new Set(row[key].external_leaves), leaves, row.declaration);
    }
  }
});

test("each second-round figure is embedded in its article with a mathematical description", () => {
  const figures = readJson("content/figures/iteration-02/index.json");
  for (const f of figures) {
    const md = readFileSync(path.join(ROOT, "content/entries", f.entry + ".md"), "utf8");
    assert.ok(md.includes("![" + f.alt + "](" + f.file + ")"), f.entry);
    const svg = readFileSync(path.join(ROOT, "content", f.file), "utf8");
    assert.ok(svg.includes("<title") && svg.includes("<desc"), f.file);
    assert.ok(readFileSync(path.join(ROOT, f.source)).length > 0);
  }
});
