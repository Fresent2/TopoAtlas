import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { inspectLeanEvidence } from "../scripts/evidence.mjs";
import { hash } from "../scripts/lib.mjs";

function fixture() {
  const root = fs.mkdtempSync(
    path.join(os.tmpdir(), "topoatlas-evidence-test-"),
  );
  fs.mkdirSync(path.join(root, "lean"));
  const source = "-- Unit-test fixture; this is not project proof evidence.\n";
  fs.writeFileSync(path.join(root, "lean", "Fixture.lean"), source);
  const sha = hash(source);
  const catalog = [
    {
      declaration: "Fixture.name",
      source: "Fixture.lean",
      source_sha256: sha,
      status: "verified",
      axioms: ["propext"],
      axiom_whitelist_passed: true,
    },
  ];
  const graph = {
    edge_direction: "dependent-to-dependency",
    method: "Lean elaborated declaration test fixture",
    nodes: [{ id: "Fixture.name" }],
    edges: [],
  };
  const audit = {
    build_exit_code: 0,
    audit_exit_code: 0,
    explicit_declarations: 1,
    source_sha256: { "Fixture.lean": sha },
  };
  return {
    root,
    catalog,
    graph,
    audit,
    remove() {
      fs.rmSync(root, { recursive: true });
    },
  };
}
test("A post-verification source edit invalidates published Lean evidence", () => {
  const f = fixture();
  try {
    assert.equal(
      inspectLeanEvidence(f.root, f.catalog, f.graph, f.audit).valid,
      true,
    );
    fs.appendFileSync(
      path.join(f.root, "lean", "Fixture.lean"),
      "-- changed\n",
    );
    const result = inspectLeanEvidence(f.root, f.catalog, f.graph, f.audit);
    assert.equal(result.valid, false);
    assert.deepEqual(result.changedSources, ["Fixture.lean"]);
  } finally {
    f.remove();
  }
});
test("A failed build or an unapproved transitive axiom cannot pass release validation", () => {
  const f = fixture();
  try {
    f.catalog[0].axioms.push("unapproved.TestAxiom");
    f.audit.build_exit_code = 1;
    const result = inspectLeanEvidence(f.root, f.catalog, f.graph, f.audit);
    assert.equal(result.valid, false);
    assert.equal(
      result.errors.some((e) => e.includes("Unapproved axiom")),
      true,
    );
    assert.equal(
      result.errors.some((e) => e.includes("did not succeed")),
      true,
    );
  } finally {
    f.remove();
  }
});
test("Proof guides and dependency graphs may not reference missing audited declarations", () => {
  const f = fixture();
  try {
    f.graph.edges.push({
      source: "Fixture.name",
      target: "missing",
      kind: "proof",
    });
    const trails = [
      {
        id: "broken-guide",
        core_declaration: "missing",
        steps: [{ declarations: ["missing"] }],
      },
    ];
    const result = inspectLeanEvidence(
      f.root,
      f.catalog,
      f.graph,
      f.audit,
      trails,
    );
    assert.equal(result.valid, false);
    assert.equal(
      result.errors.some((e) => e.includes("Dangling")),
      true,
    );
    assert.equal(
      result.errors.some((e) => e.includes("unaudited")),
      true,
    );
  } finally {
    f.remove();
  }
});
test("A later failed audit or changed audit script cannot reuse a prior successful report", () => {
  const f = fixture();
  try {
    fs.mkdirSync(path.join(f.root, "reports"));
    fs.mkdirSync(path.join(f.root, "scripts"));
    const script = 'print("audit fixture")\n';
    fs.writeFileSync(path.join(f.root, "scripts/audit.py"), script);
    f.audit.finished_at = "2026-01-01T00:00:00Z";
    f.audit.audit_inputs_sha256 = { "scripts/audit.py": hash(script) };
    fs.writeFileSync(
      path.join(f.root, "reports/lean-last-attempt.json"),
      JSON.stringify({ status: "verified", finished_at: f.audit.finished_at }),
    );
    assert.equal(
      inspectLeanEvidence(f.root, f.catalog, f.graph, f.audit).valid,
      true,
    );
    fs.writeFileSync(
      path.join(f.root, "reports/lean-last-attempt.json"),
      JSON.stringify({ status: "failed", finished_at: "2026-01-02T00:00:00Z" }),
    );
    assert.equal(
      inspectLeanEvidence(f.root, f.catalog, f.graph, f.audit).valid,
      false,
    );
    fs.writeFileSync(
      path.join(f.root, "reports/lean-last-attempt.json"),
      JSON.stringify({ status: "verified", finished_at: f.audit.finished_at }),
    );
    fs.appendFileSync(
      path.join(f.root, "scripts/audit.py"),
      "# changed after audit\n",
    );
    const result = inspectLeanEvidence(f.root, f.catalog, f.graph, f.audit);
    assert.equal(result.valid, false);
    assert.equal(
      result.errors.some((e) => e.includes("audit input changed")),
      true,
    );
  } finally {
    f.remove();
  }
});
