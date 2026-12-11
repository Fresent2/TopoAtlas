import fs from "node:fs";
import path from "node:path";
import { hash } from "./lib.mjs";
import { Validator } from "../vendor/json-schema/dist/esm/index.js";

/** Verify that the evidence describes the actual files being shipped. */
export function inspectLeanEvidence(root, catalog, graph, audit, trails = []) {
  const errors = [],
    warnings = [],
    changedSources = new Set();
  const whitelist = new Set(["propext", "Classical.choice", "Quot.sound"]);
  if (!catalog.length)
    return {
      valid: false,
      errors: ["No Lean declarations were exported."],
      warnings,
      changedSources: [],
    };
  if (audit.build_exit_code !== 0 || audit.audit_exit_code !== 0)
    errors.push("The recorded Lean build or axiom audit did not succeed.");
  if (audit.explicit_declarations !== catalog.length)
    errors.push("Lean catalog count differs from the completed audit.");
  for (const [relative, expected] of Object.entries(
    audit.audit_inputs_sha256 || {},
  )) {
    const file = path.resolve(root, relative);
    if (
      !file.startsWith(path.resolve(root) + path.sep) ||
      !fs.existsSync(file) ||
      hash(fs.readFileSync(file)) !== expected
    )
      errors.push(`Lean audit input changed after verification: ${relative}`);
  }
  const attemptFile = path.join(root, "reports/lean-last-attempt.json");
  if (fs.existsSync(attemptFile)) {
    const attempt = JSON.parse(fs.readFileSync(attemptFile, "utf8"));
    if (
      attempt.status !== "verified" ||
      attempt.finished_at !== audit.finished_at
    )
      errors.push(
        "The last Lean audit attempt is not the completed verified report.",
      );
  }
  if (fs.existsSync(path.join(root, "content/lean-catalog.schema.json"))) {
    for (const [schema, value] of [
      ["lean-catalog", catalog],
      ["lean-graph", graph],
    ]) {
      const validator = new Validator(
        JSON.parse(
          fs.readFileSync(
            path.join(root, `content/${schema}.schema.json`),
            "utf8",
          ),
        ),
      );
      const result = validator.validate(value);
      if (!result.valid)
        errors.push(
          ...result.errors.map(
            (e) => `${schema}: ${e.instanceLocation} ${e.error}`,
          ),
        );
    }
  }
  const names = new Set(),
    files = audit.source_sha256 || {};
  for (const [relative, expected] of Object.entries(files)) {
    const file = path.resolve(root, "lean", relative);
    if (!file.startsWith(path.resolve(root, "lean") + path.sep)) {
      errors.push(`Unsafe source path in Lean audit: ${relative}`);
      continue;
    }
    if (!fs.existsSync(file) || hash(fs.readFileSync(file)) !== expected) {
      changedSources.add(relative);
      errors.push(`Lean source changed after verification: ${relative}`);
    }
  }
  if (!Object.keys(files).length)
    errors.push("Lean audit has no source hashes.");
  for (const declaration of catalog) {
    const name = declaration.declaration;
    if (!name || names.has(name))
      errors.push(`Missing or duplicate Lean declaration: ${name}`);
    names.add(name);
    if (declaration.status !== "verified")
      errors.push(`Unverified declaration in release catalog: ${name}`);
    const source = declaration.source;
    if (!Object.hasOwn(files, source))
      errors.push(`Declaration source not covered by audit: ${name}`);
    if (declaration.source_sha256 !== files[source])
      errors.push(`Declaration and audit hash disagree: ${name}`);
    if (
      !Array.isArray(declaration.axioms) ||
      declaration.axioms.some((a) => !whitelist.has(a))
    )
      errors.push(`Unapproved axiom dependency: ${name}`);
    if (declaration.axiom_whitelist_passed !== true)
      errors.push(`Missing whitelist verification: ${name}`);
  }
  const graphNames = new Set((graph.nodes || []).map((n) => n.id));
  if (graphNames.size !== (graph.nodes || []).length)
    errors.push("Duplicate Lean dependency node.");
  if (graph.edge_direction !== "dependent-to-dependency")
    errors.push("Unrecognized raw Lean dependency direction.");
  if (!String(graph.method || "").includes("Lean elaborated"))
    errors.push("Missing elaborated dependency provenance.");
  for (const name of names)
    if (!graphNames.has(name))
      errors.push(`Audited declaration missing from dependency graph: ${name}`);
  for (const edge of graph.edges || []) {
    if (!graphNames.has(edge.source) || !graphNames.has(edge.target))
      errors.push("Dangling Lean dependency edge.");
    if (!["type", "proof"].includes(edge.kind))
      errors.push(`Unexpected dependency kind: ${edge.kind}`);
  }
  for (const trail of trails) {
    if (!names.has(trail.core_declaration))
      errors.push(`Core trail references unaudited conclusion: ${trail.id}`);
    for (const step of trail.steps || [])
      for (const name of step.declarations || [])
        if (!names.has(name))
          errors.push(`Proof guide references unaudited declaration: ${name}`);
  }
  return {
    valid: errors.length === 0,
    errors: [...new Set(errors)],
    warnings,
    changedSources: [...changedSources],
    checkedDeclarations: names.size,
    checkedSources: Object.keys(files).length,
    checkedTrails: trails.length,
  };
}
