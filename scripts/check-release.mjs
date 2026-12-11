#!/usr/bin/env node
/**
 * Read-only static release gate. Run from an extracted project with:
 *   node scripts/check-release.mjs
 *
 * Only reports/static-release-validation.json is written. No browser or Lean
 * process is started. In particular this is not a file:// browser test.
 * atlas.js is parsed as a fixed JSON envelope; executable JavaScript is never
 * evaluated. A failed check exits with status 1 and leaves a reviewable report.
 */
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";
import { isDeepStrictEqual } from "node:util";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const DIST = path.join(ROOT, "dist");
const startedAt = new Date().toISOString();
const errors = [], warnings = [], categories = {};
const counters = {
  byteComparisons: 0, htmlDocuments: 0, cssFiles: 0, resourceReferences: 0,
  nativeFragments: 0, articleAnchors: 0, externalNavigationLinks: 0,
  inlineDataResources: 0, dynamicFragmentsNotExecuted: 0,
  markdownSources: 0, originalFigures: 0, leanSourceDownloads: 0,
  renderedArticles: 0, renderedFormulas: 0,
};
let atlas, sourceEntries = [], sourceModules = [], leanInspection;
const category = (name) => categories[name] ||= { total: 0, passed: 0, failed: 0 };
const relative = (file) => path.relative(ROOT, file).split(path.sep).join("/");
const digest = (bytes) => crypto.createHash("sha256").update(bytes).digest("hex");
function check(group, ok, code, file, message, details) {
  const stats = category(group);
  stats.total++;
  stats[ok ? "passed" : "failed"]++;
  if (!ok) errors.push({ category: group, code, path: file, message, ...(details ? { details } : {}) });
  return Boolean(ok);
}
function guard(group, action) {
  try { return action(); }
  catch (error) { check(group, false, "CHECK_EXCEPTION", "", error.message); return undefined; }
}
function read(file, group = "files") {
  try {
    const stat = fs.statSync(file);
    if (!stat.isFile()) throw Error("Expected a regular file");
    return fs.readFileSync(file);
  } catch (error) {
    check(group, false, "FILE_UNREADABLE", relative(file), error.message);
    return undefined;
  }
}
function json(file, group) {
  const bytes = read(file, group);
  if (!bytes) return undefined;
  try { return JSON.parse(bytes.toString("utf8")); }
  catch (error) { check(group, false, "INVALID_JSON", relative(file), error.message); return undefined; }
}
function same(group, actual, expected, file, message) {
  return check(group, isDeepStrictEqual(actual, expected), "VALUE_MISMATCH", file, message);
}
function equalFiles(source, dest, group) {
  const a = read(path.join(ROOT, source), group), b = read(path.join(DIST, dest), group);
  counters.byteComparisons++;
  return check(group, Boolean(a && b && a.equals(b)), "BYTE_MISMATCH", `dist/${dest}`,
    `Published bytes must equal ${source}.`, a && b ? { sourceSha256: digest(a), publishedSha256: digest(b) } : undefined);
}
function filesIn(directory, group) {
  if (!fs.existsSync(directory)) {
    check(group, false, "DIRECTORY_MISSING", relative(directory), "Required directory is missing.");
    return [];
  }
  const result = [];
  for (const entry of fs.readdirSync(directory, { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))) {
    const full = path.join(directory, entry.name);
    if (entry.isDirectory()) result.push(...filesIn(full, group));
    else if (entry.isSymbolicLink()) {
      // The release is designed to be a self-contained, portable copy.
      check(group, false, "SYMLINK_IN_RELEASE_TREE", relative(full), "Copy the real file into the release instead of a symbolic link.");
    } else if (entry.isFile()) result.push(full);
  }
  return result;
}
function compareTree(source, dest, group) {
  const sourceRoot = path.join(ROOT, source), destRoot = path.join(DIST, dest);
  const sourceFiles = filesIn(sourceRoot, group), destFiles = filesIn(destRoot, group);
  const names = (root, files) => files.map((f) => path.relative(root, f).split(path.sep).join("/")).sort();
  const expected = names(sourceRoot, sourceFiles);
  same(group, names(destRoot, destFiles), expected, `dist/${dest}`, "Published file set must match the source tree.");
  for (const name of expected) equalFiles(`${source}/${name}`, `${dest}/${name}`, group);
  return expected;
}

// 1. Byte-for-byte assets, schema, third-party notices and source illustrations.
guard("assets", () => {
  for (const [source, dest] of [
    ["src/index.html", "index.html"], ["src/app.js", "assets/app.js"],
    ["src/core.js", "assets/core.js"], ["src/style.css", "assets/style.css"],
    ["src/torus.js", "assets/torus.js"], ["src/torus-webgl.js","assets/torus-webgl.js"],
    ["src/acceptance.js","assets/acceptance.js"], ["vendor/three/three.min.js","vendor/three/three.min.js"],
    ["public/favicon.svg", "assets/favicon.svg"],
    ["vendor/katex/dist/katex.min.css", "vendor/katex/katex.min.css"],
    ["vendor/cytoscape/dist/cytoscape.min.js", "vendor/cytoscape/cytoscape.min.js"],
  ]) equalFiles(source, dest, "assets");
  compareTree("vendor/katex/dist/fonts", "vendor/katex/fonts", "assets");
  for (const name of ["entry", "graph", "lean-graph", "lean-catalog"])
    equalFiles(`content/${name}.schema.json`, `data/${name}.schema.json`, "catalog");
  for (const file of ["LICENSE", "THIRD-PARTY-NOTICES.md", "vendor/manifest.json",
    ...["katex", "marked", "cytoscape", "json-schema", "three"].map((name) => `vendor/${name}/LICENSE`)])
    equalFiles(file, file, "licenses");
  const figures = compareTree("content/figures", "figures", "figures");
  counters.originalFigures = figures.filter((f) => f.endsWith(".svg")).length;
});

// 2. Parse the generated data without eval, Function, vm, or a browser.
guard("catalog", () => {
  const bytes = read(path.join(DIST, "data/atlas.js"), "catalog");
  if (!bytes) return;
  const text = bytes.toString("utf8"), prefix = "window.TOPOATLAS=", suffix = ";\n";
  if (!check("catalog", text.startsWith(prefix) && text.endsWith(suffix), "ATLAS_ENVELOPE", "dist/data/atlas.js",
    "Expected the exact window.TOPOATLAS=<JSON>; newline envelope.")) return;
  try { atlas = JSON.parse(text.slice(prefix.length, -suffix.length)); }
  catch (error) { check("catalog", false, "ATLAS_JSON", "dist/data/atlas.js", error.message); return; }
  check("catalog", atlas?.build?.partial === false, "PARTIAL_BUILD", "dist/data/atlas.js", "A release must be a strict, complete build.");
  check("catalog", atlas?.quality?.valid === true && atlas.quality.errors?.length === 0,
    "CONTENT_VALIDATION", "dist/data/atlas.js", "Published content validation must have no errors.");
  check("catalog", Array.isArray(atlas.entries) && atlas.entries.length > 0,
    "EMPTY_CATALOG", "dist/data/atlas.js", "The published catalog must contain entries.");
});

// Import existing deterministic validators only after the basic checks so that
// a damaged vendor dependency still produces the machine-readable report.
let lib, inspectLeanEvidence;
try {
  lib = await import("./lib.mjs");
  ({ inspectLeanEvidence } = await import("./evidence.mjs"));
} catch (error) {
  check("dependencies", false, "VALIDATOR_IMPORT", "scripts/lib.mjs", error.message);
}

guard("catalog", () => {
  if (!lib || !atlas) return;
  sourceEntries = lib.loadEntries();
  sourceModules = json(path.join(ROOT, "content/modules.json"), "catalog") || [];
  const pathways = json(path.join(ROOT, "content/pathways.json"), "catalog");
  const references = json(path.join(ROOT, "content/references/bibliography.json"), "catalog");
  const validated = lib.validateCatalog(sourceEntries);
  check("catalog", validated.valid, "SOURCE_CATALOG_INVALID", "content/catalog", "Source catalog validation failed.", validated.errors);
  warnings.push(...validated.warnings.map((message) => ({ category: "catalog", message })));
  same("catalog", atlas.modules, sourceModules, "dist/data/atlas.js", "Modules differ from source.");
  same("catalog", atlas.pathways, pathways, "dist/data/atlas.js", "Learning pathways differ from source.");
  same("catalog", atlas.references, references, "dist/data/atlas.js", "Bibliography differs from source.");
  same("catalog", json(path.join(DIST, "data/knowledge-catalog.json"), "catalog"), sourceEntries,
    "dist/data/knowledge-catalog.json", "Downloadable knowledge catalog differs from the sorted source catalog.");
  const expectedIds = sourceEntries.map((entry) => entry.id);
  same("catalog", atlas.entries.map((entry) => entry.id), expectedIds, "dist/data/atlas.js", "Entry identity or order differs from source.");
  check("catalog", new Set(expectedIds).size === expectedIds.length, "DUPLICATE_ENTRY", "content/catalog", "Entry identifiers must be unique.");
  const rawMarkdown = filesIn(path.join(ROOT, "content/entries"), "markdown")
    .filter((file) => file.endsWith(".md")).map((file) => path.basename(file)).sort();
  same("markdown", rawMarkdown, expectedIds.map((id) => `${id}.md`).sort(), "content/entries", "Every Markdown source must have exactly one catalog entry.");
  const publishedMarkdown = filesIn(path.join(DIST, "sources"), "markdown")
    .filter((file) => file.endsWith(".md")).map((file) => path.relative(path.join(DIST, "sources"), file).split(path.sep).join("/")).sort();
  same("markdown", publishedMarkdown, rawMarkdown, "dist/sources", "Published Markdown file set differs from source.");
  const expectedGraph = lib.knowledgeGraph(sourceEntries);
  same("catalog", atlas.graph, expectedGraph, "dist/data/atlas.js", "Embedded prerequisite graph differs from source.");
  same("catalog", json(path.join(DIST, "data/concept-graph.json"), "catalog"), expectedGraph,
    "dist/data/concept-graph.json", "Exported prerequisite graph differs from source.");
  const byId = new Map(atlas.entries.map((entry) => [entry.id, entry]));
  const titles = new Map(sourceEntries.map((entry) => [entry.id, entry.title]));
  for (const source of sourceEntries) {
    const compiled = byId.get(source.id);
    if (!compiled) continue;
    for (const [key, value] of Object.entries(source)) {
      if (key !== "formalMappings") same("catalog", compiled[key], value, `dist/data/atlas.js:${source.id}.${key}`, "Published metadata differs from source.");
    }
    equalFiles(`content/entries/${source.id}.md`, `sources/${source.id}.md`, "markdown");
    const bytes = read(path.join(ROOT, "content/entries", `${source.id}.md`), "markdown");
    if (!bytes) continue;
    const md = bytes.toString("utf8"), rendered = lib.renderMarkdown(md, { id: source.id, titles });
    counters.markdownSources++;
    counters.renderedArticles++;
    counters.renderedFormulas += rendered.mathFormulas.length;
    same("markdown", compiled.markdown, md, `dist/data/atlas.js:${source.id}`, "Embedded Markdown differs from source.");
    same("markdown", compiled.sourceHash, digest(bytes), `dist/data/atlas.js:${source.id}`, "Markdown SHA-256 differs from source.");
    same("rendering", compiled.html, rendered.html, `dist/data/atlas.js:${source.id}`, "Rendered article is stale or differs from the current renderer.");
    same("rendering", compiled.toc, rendered.toc, `dist/data/atlas.js:${source.id}`, "Section table of contents differs from rendered source.");
    same("rendering", compiled.formulas, rendered.mathFormulas.length, `dist/data/atlas.js:${source.id}`, "Formula count differs from rendered source.");
    check("rendering", rendered.mathErrors.length === 0, "MATH_RENDER_ERROR", `content/entries/${source.id}.md`, "Formula rendering failed.", rendered.mathErrors);
    const han = (md.match(/[\u3400-\u9fff]/g) || []).length;
    same("rendering", compiled.hanCharacters, han, `dist/data/atlas.js:${source.id}`, "Han character count differs from source.");
    same("rendering", compiled.readMinutes, Math.max(3, Math.ceil(han / 250 + rendered.mathFormulas.length / 8)),
      `dist/data/atlas.js:${source.id}`, "Reading estimate differs from current build convention.");
    const plain = md.replace(/<[^>]*>/g, " ").replace(/\[[^\]]+\]\([^)]*\)/g, " ")
      .replace(/[#*$`>]/g, " ").replace(/\s+/g, " ").trim();
    same("rendering", compiled.searchText, plain, `dist/data/atlas.js:${source.id}`, "Search text differs from source.");
  }
  const hashInput = { entries: atlas.entries.map(({ html, searchText, ...entry }) => entry),
    modules: atlas.modules, pathways: atlas.pathways, references: atlas.references, graph: atlas.graph,
    candidatePlan: json(path.join(ROOT,"content/acceptance-plan.json"),"catalog") };
  same("catalog", atlas.build.contentHash, digest(JSON.stringify(hashInput)), "dist/data/atlas.js", "Content hash is inconsistent with the published payload.");
});

// 3. Verify the current Lean audit, its exact published copies and all downloads.
guard("lean", () => {
  if (!atlas || !inspectLeanEvidence) return;
  const catalogRaw = json(path.join(ROOT, "reports/lean-catalog.json"), "lean");
  const catalog = Array.isArray(catalogRaw) ? catalogRaw : catalogRaw?.declarations || catalogRaw?.entries || [];
  const graph = json(path.join(ROOT, "reports/lean-dependencies.json"), "lean");
  const auditPath = fs.existsSync(path.join(ROOT, "reports/lean-audit.json")) ? "reports/lean-audit.json" : "reports/lean-verification.json";
  const audit = json(path.join(ROOT, auditPath), "lean");
  const trails = json(path.join(ROOT, "reports/lean-core-trails.json"), "lean");
  if (!graph || !audit || !trails) return;
  leanInspection = inspectLeanEvidence(ROOT, catalog, graph, audit, trails);
  check("lean", leanInspection.valid, "LEAN_EVIDENCE_INVALID", auditPath, "The current sources and evidence do not form a verified snapshot.", leanInspection.errors);
  warnings.push(...leanInspection.warnings.map((message) => ({ category: "lean", message })));
  for (const [key, expected] of Object.entries({ catalog, graph, audit, trails }))
    same("lean", atlas.lean?.[key], expected, `dist/data/atlas.js:lean.${key}`, "Embedded Lean evidence differs from the current audited report.");
  same("lean", json(path.join(DIST, "data/lean-catalog.json"), "lean"), catalog,
    "dist/data/lean-catalog.json", "Exported Lean catalog differs from the current audit.");
  same("lean", json(path.join(DIST, "data/proof-dependencies.json"), "lean"), graph,
    "dist/data/proof-dependencies.json", "Exported proof dependencies differ from the current audit.");
  const register = json(path.join(ROOT,"reports/acceptance-catalog.json"),"lean");
  const summary = json(path.join(ROOT,"reports/acceptance-summary.json"),"lean");
  same("lean", atlas.acceptance?.summary, summary, "reports/acceptance-summary.json", "Embedded acceptance summary differs from audit.");
  same("lean", atlas.acceptance?.candidates, register.map(({statements, compilation, sources, ...row}) =>
    ({...row, declarations:statements.map(s => s.declaration)})), "reports/acceptance-catalog.json", "Published register differs from full register.");
  same("lean", atlas.acceptance?.closures, json(path.join(ROOT,"reports/core-dependency-closures.json"),"lean"),
    "reports/core-dependency-closures.json", "Published transitive closures differ from report.");
  const plan = json(path.join(ROOT,"content/acceptance-plan.json"),"lean");
  const planned = [...plan.verified, ...plan.open];
  same("lean", [register.length, summary.candidates, summary.strictly_verified_candidates, summary.open_candidates, summary.knowledge_entries],
    [planned.length, planned.length, plan.verified.length, plan.open.length, sourceEntries.length],
    "reports/acceptance-summary.json", "Candidate counts or knowledge scope disagree with the plan.");
  const byDeclaration = new Map(catalog.map(d => [d.declaration,d]));
  for (const [i, row] of register.entries()) {
    const item = planned[i];
    check("lean", item?.title === row.title && item?.knowledge_id === row.knowledge_id &&
      (row.status === "open" ? (row.target_statement?.length > 0 && row.target_statement === item.target_statement &&
        row.scope === item.assumptions && row.obstacle === item.obstacle && !row.statements.length)
        : item.declarations?.length === row.statements.length),
      "CANDIDATE_PLAN_MISMATCH", row.candidate_id, "Candidate diverges from its mathematical target or open conditions.");
  }
  for (const row of register) {
    check("lean", row.faculty_accepted === null && (row.status !== "verified" || row.statements.length > 0),
      "UNSUPPORTED_ACCEPTANCE", row.candidate_id, "Invalid candidate or unsupported faculty claim.");
    for (const statement of row.statements) {
      const verified = byDeclaration.get(statement.declaration);
      check("lean", verified?.statement === statement.statement && statement.source_sha256 === verified?.source_sha256 &&
        statement.line === verified?.line && row.compilation?.finished_at === audit.finished_at,
        "STALE_ACCEPTANCE", row.candidate_id, "Candidate statement differs from latest kernel export.");
    }
  }
  const knowledgeIds = new Set(sourceEntries.map((entry) => entry.id));
  for (const item of [...catalog, ...trails]) for (const id of item.knowledge_ids || [])
    check("lean", knowledgeIds.has(id), "DANGLING_LEAN_KNOWLEDGE_LINK", item.declaration || item.id,
      `Lean evidence references unknown knowledge entry ${id}.`);
  const sources = Object.keys(audit.source_sha256 || {}).filter((file) => file.endsWith(".lean")).sort();
  check("lean", sources.length > 0, "NO_LEAN_SOURCES", auditPath, "The audit must include downloadable Lean source files.");
  const embedded = Array.isArray(atlas.lean?.files) ? atlas.lean.files : [];
  same("lean", embedded.map((file) => file.path), sources, "dist/data/atlas.js:lean.files", "Embedded Lean source file set or order differs from the audit.");
  const downloaded = filesIn(path.join(DIST, "sources/lean"), "lean").map((file) => path.relative(path.join(DIST, "sources/lean"), file).split(path.sep).join("/")).sort();
  same("lean", downloaded, sources, "dist/sources/lean", "Downloadable Lean file set differs from the audit.");
  const byPath = new Map(embedded.map((file) => [file.path, file.content]));
  for (const source of sources) {
    const sourceFile = path.resolve(ROOT, "lean", source);
    if (!check("lean", sourceFile.startsWith(path.join(ROOT, "lean") + path.sep), "UNSAFE_LEAN_PATH", source, "Lean source path must stay inside lean/.")) continue;
    equalFiles(`lean/${source}`, `sources/lean/${source}`, "lean");
    const bytes = read(sourceFile, "lean");
    if (!bytes) continue;
    same("lean", digest(bytes), audit.source_sha256[source], `lean/${source}`, "Lean source differs from the audit hash.");
    same("lean", byPath.get(source), bytes.toString("utf8"), `dist/data/atlas.js:lean.files:${source}`, "Embedded Lean source differs from the audited file.");
    counters.leanSourceDownloads++;
  }
  // Deliberately exclude this gate's own report: it is written after the build,
  // and comparing it to an older dist copy would create a self-reference cycle.
  for (const report of ["lean-catalog.json", "lean-dependencies.json", path.basename(auditPath),
    "lean-core-trails.json", "lean-last-attempt.json", "lean-environment.json", "lean-selected.json",
    "lean-independent-verification.json", "lean-release-check.json", "lean-platform-regression.json",
    "acceptance-catalog.json", "acceptance-summary.json", "core-dependency-closures.json",
    "model-comparisons.json", "iteration-02-mathematical-review.json", "proof-review-cases.json",
    "iteration-02-arithmetic.json", "knowledge-release-summary.json", "RELEASE.json", "work-session.json"])
    equalFiles(`reports/${report}`, `evidence/${report}`, "lean");
  const byId = new Map(atlas.entries.map((entry) => [entry.id, entry]));
  for (const entry of sourceEntries) {
    const mappings = [...entry.formalMappings, ...catalog.filter((declaration) =>
      (declaration.knowledge_ids || declaration.knowledgeIds || []).includes(entry.id)).map((declaration) => ({
        declaration: declaration.declaration || declaration.name,
        coverage: declaration.coverage || "partial", status: declaration.status || "unverified",
        source: declaration.source || declaration.file, origin: declaration.origin,
        role: declaration.role || "support", kind: declaration.kind,
        summary: declaration.description || declaration.summary || declaration.statement || "",
      }))];
    // JSON serialization intentionally matches omitted undefined fields in atlas.
    same("lean", byId.get(entry.id)?.formalMappings, JSON.parse(JSON.stringify(mappings)),
      `dist/data/atlas.js:${entry.id}.formalMappings`, "Knowledge-to-Lean mappings differ from current metadata and the audited catalog.");
  }
});

// 4. A small, non-executing HTML tokenizer. Quoted > characters and raw script /
// style content are handled explicitly; mathematical text is never executed.
function entities(text) {
  return String(text).replace(/&(#x[\da-f]+|#\d+|amp|quot|apos|lt|gt);/gi, (_, entity) => {
    const values = { amp: "&", quot: '"', apos: "'", lt: "<", gt: ">" };
    if (entity[0] !== "#") return values[entity.toLowerCase()];
    const value = entity[1].toLowerCase() === "x" ? parseInt(entity.slice(2), 16) : parseInt(entity.slice(1), 10);
    return value > 0 && value <= 0x10ffff ? String.fromCodePoint(value) : "\ufffd";
  });
}
function attributes(raw) {
  const attrs = {};
  const pattern = /([^\s=/>]+)(?:\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+)))?/g;
  for (const match of raw.matchAll(pattern)) attrs[match[1].toLowerCase()] = entities(match[2] ?? match[3] ?? match[4] ?? "");
  return attrs;
}
function* htmlTokens(html) {
  const lower = html.toLowerCase();
  let position = 0;
  while ((position = html.indexOf("<", position)) !== -1) {
    if (html.startsWith("<!--", position)) {
      const close = html.indexOf("-->", position + 4);
      position = close === -1 ? html.length : close + 3;
      continue;
    }
    let end = position + 1, quote = "";
    for (; end < html.length; end++) {
      const char = html[end];
      if (quote) { if (char === quote) quote = ""; }
      else if (char === '"' || char === "'") quote = char;
      else if (char === ">") break;
    }
    const raw = html.slice(position + 1, end), match = /^\s*([a-z][\w:-]*)([\s\S]*)$/i.exec(raw);
    position = end + 1;
    if (!match) continue;
    const name = match[1].toLowerCase(), token = { name, attrs: attributes(match[2]) };
    if (["script", "style", "textarea", "title"].includes(name)) {
      const close = lower.indexOf(`</${name}`, position);
      token.text = html.slice(position, close === -1 ? html.length : close);
      position = close === -1 ? html.length : close;
    }
    // Consume one token at a time. Retaining hundreds of thousands of tag
    // objects is unnecessary for these checks and is slow on older V8 builds.
    yield token;
  }
}
const documents = new Map(), references = [];
function cssReferences(css, owner) {
  const clean = css.replace(/\/\*[\s\S]*?\*\//g, "");
  for (const match of clean.matchAll(/url\(\s*(?:"([^"]*)"|'([^']*)'|([^)]*?))\s*\)/gi))
    references.push({ owner, value: match[1] ?? match[2] ?? match[3], runtime: true, kind: "css-url" });
  for (const match of clean.matchAll(/@import\s+(?:"([^"]+)"|'([^']+)')/gi))
    references.push({ owner, value: match[1] ?? match[2], runtime: true, kind: "css-import" });
}
function srcsetReferences(value, owner) {
  // Follow the URL/descriptor boundaries of srcset rather than splitting every
  // comma: data URLs themselves can contain commas. Later candidates must still
  // be inspected even when an earlier candidate is an inline data resource.
  let position = 0;
  while (position < value.length) {
    while (position < value.length && /[\s,]/.test(value[position])) position++;
    const start = position;
    while (position < value.length && !/\s/.test(value[position])) position++;
    let url = value.slice(start, position);
    if (!url) break;
    const endedWithComma = url.endsWith(",");
    url = url.replace(/,+$/, "");
    if (url) references.push({ owner, value: url, runtime: true, kind: "srcset" });
    if (endedWithComma) continue;
    let parentheses = 0;
    while (position < value.length) {
      const char = value[position++];
      if (char === "(") parentheses++;
      else if (char === ")") parentheses = Math.max(0, parentheses - 1);
      else if (char === "," && parentheses === 0) break;
    }
  }
}
guard("resources", () => {
  const all = filesIn(DIST, "resources");
  for (const file of all.filter((item) => item.endsWith(".html"))) {
    const html = fs.readFileSync(file, "utf8"), ids = new Set(), tokens = htmlTokens(html);
    counters.htmlDocuments++;
    documents.set(file, { html, ids });
    for (const { name, attrs, text } of tokens) {
      if (Object.hasOwn(attrs, "id")) {
        check("anchors", !ids.has(attrs.id), "DUPLICATE_HTML_ID", relative(file), `Duplicate id ${attrs.id}.`);
        ids.add(attrs.id);
      }
      if (attrs.style) cssReferences(attrs.style, file);
      if (name === "style") cssReferences(text || "", file);
      for (const attr of ["src", "poster"]) if (attrs[attr])
        references.push({ owner: file, value: attrs[attr], runtime: true, kind: `${name}:${attr}` });
      if (attrs.href || attrs["xlink:href"]) references.push({ owner: file, value: attrs.href || attrs["xlink:href"],
        runtime: !["a", "area"].includes(name), kind: `${name}:href` });
      if (name === "object" && attrs.data) references.push({ owner: file, value: attrs.data, runtime: true, kind: "object:data" });
      if (attrs.srcset) srcsetReferences(attrs.srcset, file);
      if (name === "meta" && attrs["http-equiv"]?.toLowerCase() === "refresh") {
        const refresh = /(?:^|;)\s*url\s*=\s*(.*)$/i.exec(attrs.content || "");
        if (refresh) references.push({ owner: file, value: refresh[1].replace(/^['"]|['"]$/g, ""), runtime: true, kind: "meta:refresh" });
      }
    }
  }
  for (const file of all.filter((item) => item.endsWith(".css"))) {
    counters.cssFiles++;
    cssReferences(fs.readFileSync(file, "utf8"), file);
  }
  for (const ref of references) {
    counters.resourceReferences++;
    const value = ref.value.trim();
    if (!value) continue;
    if (/^data:/i.test(value)) { counters.inlineDataResources++; continue; }
    const protocol = /^(?:[a-z][a-z0-9+.-]*:|\/\/)/i.test(value);
    if (protocol) {
      if (ref.runtime || /^javascript:/i.test(value)) check("resources", false, "EXTERNAL_RUNTIME_RESOURCE", relative(ref.owner),
        `Runtime resource must be available inside the static release: ${value}`, { kind: ref.kind });
      else counters.externalNavigationLinks++;
      continue;
    }
    if (!check("resources", !value.startsWith("/"), "ROOT_ABSOLUTE_RESOURCE", relative(ref.owner),
      `Root-absolute URL is not portable when the release is opened offline: ${value}`)) continue;
    const hashAt = value.indexOf("#"), beforeHash = hashAt < 0 ? value : value.slice(0, hashAt);
    let fragment = hashAt < 0 ? "" : value.slice(hashAt + 1), pathname = beforeHash.split("?")[0];
    try { pathname = decodeURIComponent(pathname); fragment = decodeURIComponent(fragment); }
    catch { check("resources", false, "INVALID_URL_ENCODING", relative(ref.owner), `Invalid URL encoding: ${value}`); continue; }
    const target = pathname ? path.resolve(path.dirname(ref.owner), pathname) : ref.owner;
    if (!check("resources", target.startsWith(DIST + path.sep), "ESCAPING_RESOURCE", relative(ref.owner),
      `Resource leaves the published dist directory: ${value}`)) continue;
    const exists = fs.existsSync(target) && fs.statSync(target).isFile();
    if (!check("resources", exists, "MISSING_RESOURCE", relative(ref.owner), `Missing local resource: ${value}`)) continue;
    if (!fragment || ref.kind.startsWith("css-") || !documents.has(target)) continue;
    const isBook = ref.owner === path.join(DIST, "reading.html") || ref.owner.startsWith(path.join(DIST, "volumes") + path.sep);
    if (isBook && fragment.startsWith("/entry/")) {
      check("anchors", false, "SCRIPT_DEPENDENT_BOOK_LINK", relative(ref.owner), `Reading editions must use native article anchors: ${value}`);
      continue;
    }
    // main is inserted by the app. Its presence is a browser assertion, not a
    // static HTML assertion; never report this exception as a browser pass.
    if (!isBook && target === path.join(DIST, "index.html") && (fragment === "main" || fragment.startsWith("/"))) {
      counters.dynamicFragmentsNotExecuted++;
      continue;
    }
    counters.nativeFragments++;
    if (fragment.startsWith("article-")) counters.articleAnchors++;
    check("anchors", documents.get(target).ids.has(fragment), "MISSING_FRAGMENT", relative(ref.owner),
      `Native fragment does not exist in ${relative(target)}: #${fragment}`);
  }
});

// 5. Reading editions must contain the exact current rendered articles and
// native links. This detects stale text even if every linked file still exists.
guard("books", () => {
  if (!atlas || !sourceEntries.length) return;
  const byId = new Map(atlas.entries.map((entry) => [entry.id, entry]));
  const expectedBooks = [{ file: "reading.html", ids: sourceEntries.map((entry) => entry.id), base: "" },
    ...sourceModules.map((module) => ({ file: `volumes/${module.id}.html`,
      ids: sourceEntries.filter((entry) => entry.module === module.id).map((entry) => entry.id), base: "../" }))];
  for (const book of expectedBooks) {
    const doc = documents.get(path.join(DIST, book.file));
    if (!check("books", Boolean(doc), "MISSING_READING_EDITION", `dist/${book.file}`, "Required reading edition is missing.")) continue;
    same("books", [...doc.ids].filter((id) => id.startsWith("article-")).sort(), book.ids.map((id) => `article-${id}`).sort(),
      `dist/${book.file}`, "Reading edition article set differs from its catalog module.");
    const localIds = new Set(book.ids);
    for (const id of book.ids) {
      const entry = byId.get(id);
      if (!entry) continue;
      const html = entry.html.replace(/id="section-/g, `id="${id}-section-`)
        .replace(/href="#\/entry\/([A-Z]+-\d+)"/g, (_, target) => `href="${localIds.has(target) ? "" : book.base + "reading.html"}#article-${target}"`)
        .replace(/src="figures\//g, `src="${book.base}figures/`);
      check("books", doc.html.includes(html), "STALE_BOOK_ARTICLE", `dist/${book.file}:${id}`, "Reading edition does not contain the exact current rendered article and native links.");
    }
  }
});

// 6. Recompute advertised counts and verify the atomic build report.
try {
  const { studentGuide, GUIDE_DOCUMENTS } = await import("./guide.mjs");
  const guide = studentGuide(ROOT);
  const bytes = read(path.join(DIST, "guide.html"), "guide");
  same("guide", bytes?.toString("utf8"), guide.html, "dist/guide.html", "Student guide differs from its maintained source and renderer.");
  for (const [source, target] of GUIDE_DOCUMENTS) equalFiles(source, target, "guide");
} catch (error) {
  check("guide", false, "GUIDE_RENDER_FAILED", "docs/USER-GUIDE.md", error.message);
}

guard("build", () => {
  if (!atlas) return;
  const entries = atlas.entries, catalog = atlas.lean?.catalog || [];
  const stats = {
    entries: entries.length, modules: atlas.modules.length,
    completeProofs: entries.filter((entry) => entry.proofLevel === "complete").length,
    workedExamples: entries.filter((entry) => entry.proofLevel === "worked-example").length,
    definitions: entries.filter((entry) => entry.kind === "definition").length,
    theorems: entries.filter((entry) => entry.kind === "theorem").length,
    figures: counters.originalFigures, edges: atlas.graph.edges.length,
    formulas: entries.reduce((sum, entry) => sum + entry.formulas, 0),
    hanCharacters: entries.reduce((sum, entry) => sum + entry.hanCharacters, 0),
    leanDeclarations: catalog.length,
    leanVerified: catalog.filter((declaration) => declaration.status === "verified").length,
    mappedEntries: entries.filter((entry) => entry.formalMappings.some((mapping) => mapping.status === "verified")).length,
  };
  same("build", atlas.stats, stats, "dist/data/atlas.js:stats", "Displayed statistics disagree with the actual published catalog.");
  equalFiles("reports/build-report.json", "evidence/build-report.json", "build");
  const report = json(path.join(ROOT, "reports/build-report.json"), "build");
  if (report) {
    same("build", report.stats, stats, "reports/build-report.json", "Build report statistics disagree with the published payload.");
    for (const [key, value] of Object.entries(atlas.build)) same("build", report[key], value, "reports/build-report.json", `Build report ${key} differs from the published payload.`);
    check("build", report.valid === true && report.evidenceValid === true && report.errors?.length === 0 && report.mathErrors?.length === 0,
      "BUILD_NOT_VALID", "reports/build-report.json", "The build report must record a successful content, formula and Lean evidence gate.");
  }
});

const summary = Object.values(categories).reduce((result, group) => ({
  total: result.total + group.total, passed: result.passed + group.passed, failed: result.failed + group.failed,
}), { total: 0, passed: 0, failed: 0 });
const report = {
  schemaVersion: 1, startedAt, finishedAt: new Date().toISOString(),
  status: errors.length ? "failed" : "passed", valid: errors.length === 0,
  scope: "static-release-consistency", nodeVersion: process.version,
  build: atlas?.build || null, stats: atlas?.stats || null,
  checks: { ...summary, categories }, counters,
  leanEvidence: leanInspection || null, errors, warnings,
  browserExecution: { performed: false, fileProtocolTested: false, httpRuntimeTested: false },
  limitations: [
    "This gate reads files and validates static HTML/CSS references. It does not execute JavaScript, open a browser, or test interactions.",
    "A browser refusing file:// access is not a passed runtime test. Native browser and HTTP checks must be recorded separately in QA.",
    "Inline app routes and the app-created main anchor are left for browser QA. External citation links are navigation, not runtime dependencies.",
    "Lean evidence is checked against current hashes and reports; this script does not rerun the Lean compiler or prove geometric comparison theorems.",
    "The gate report itself is excluded from copied-evidence equality checks to avoid a build/report self-reference cycle. Copy its latest result into the release evidence after this gate if desired.",
  ],
};
fs.mkdirSync(path.join(ROOT, "reports"), { recursive: true });
fs.writeFileSync(path.join(ROOT, "reports/static-release-validation.json"), `${JSON.stringify(report, null, 2)}\n`, "utf8");
console.log(`Static release gate: ${report.status.toUpperCase()} — ${summary.passed}/${summary.total} checks passed; ${errors.length} errors.`);
console.log(`${counters.htmlDocuments} HTML documents, ${counters.cssFiles} CSS files, ${counters.resourceReferences} references, ${counters.articleAnchors} native article links.`);
console.log(`${counters.markdownSources} Markdown sources, ${counters.originalFigures} original SVGs, ${counters.leanSourceDownloads} audited Lean downloads.`);
console.log("Browser execution: not performed (including file://). Report: reports/static-release-validation.json");
for (const error of errors.slice(0, 30)) console.error(`[${error.code}] ${error.path}: ${error.message}`);
if (errors.length > 30) console.error(`... ${errors.length - 30} further errors are recorded in the JSON report.`);
process.exitCode = errors.length ? 1 : 0;
