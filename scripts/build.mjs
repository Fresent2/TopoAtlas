import fs from "node:fs";
import path from "node:path";
import { inspectLeanEvidence } from "./evidence.mjs";
import { studentGuide, GUIDE_DOCUMENTS } from "./guide.mjs";
import {
  ROOT,
  readJson,
  loadEntries,
  validateCatalog,
  renderMarkdown,
  knowledgeGraph,
  hash,
  esc,
  allFiles,
} from "./lib.mjs";
const started = Date.now(),
  partial = process.argv.includes("--partial");
const finalOut = path.join(ROOT, "dist"),
  out = path.join(ROOT, ".build-stage");
const readOptional = (p, fallback) =>
  fs.existsSync(path.join(ROOT, p)) ? readJson(p) : fallback;
const entries = loadEntries(),
  titles = new Map(entries.map((e) => [e.id, e.title]));
if (!entries.length && !partial) throw Error("No content entries.");
const checked = validateCatalog(entries, { partial });
if (!checked.valid && !partial)
  throw Error(checked.errors.slice(0, 20).join("\n"));
const modules = readJson("content/modules.json"),
  pathways = readJson("content/pathways.json");
const warnings = [],
  mathErrors = [];
const compiled = entries.map((e) => {
  const md = fs.readFileSync(
    path.join(ROOT, "content/entries", `${e.id}.md`),
    "utf8",
  );
  const r = renderMarkdown(md, { id: e.id, titles });
  mathErrors.push(...r.mathErrors);
  const han = (md.match(/[\u3400-\u9fff]/g) || []).length;
  const plain = md
    .replace(/<[^>]*>/g, " ")
    .replace(/\[[^\]]+\]\([^)]*\)/g, " ")
    .replace(/[#*$`>]/g, " ")
    .replace(/\s+/g, " ")
    .trim();
  return {
    ...e,
    markdown: md,
    html: r.html,
    toc: r.toc,
    formulas: r.mathFormulas.length,
    hanCharacters: han,
    readMinutes: Math.max(3, Math.ceil(han / 250 + r.mathFormulas.length / 8)),
    searchText: plain,
    sourceHash: hash(md),
  };
});
if (mathErrors.length && !partial) {
  fs.writeFileSync(
    path.join(ROOT, "reports/math-errors.json"),
    JSON.stringify(mathErrors, null, 2),
  );
  throw Error(
    `${mathErrors.length} invalid formulas; see reports/math-errors.json`,
  );
}
const cleanupOptions = { recursive: true, maxRetries: 8, retryDelay: 150 };
if (fs.existsSync(out)) fs.rmSync(out, cleanupOptions);
for (const p of [
  "assets",
  "data",
  "vendor/katex",
  "vendor/cytoscape",
  "figures",
  "sources",
  "volumes",
  "evidence",
])
  fs.mkdirSync(path.join(out, p), { recursive: true });
const cp = (src, dest) => {
  const s = path.join(ROOT, src);
  if (fs.existsSync(s)) fs.cpSync(s, path.join(out, dest), { recursive: true });
  else warnings.push(`Missing optional file: ${src}`);
};
cp("src/index.html", "index.html");
cp("src/app.js", "assets/app.js");
cp("src/core.js", "assets/core.js");
cp("src/torus.js", "assets/torus.js");
cp("src/torus-webgl.js", "assets/torus-webgl.js");
cp("vendor/three", "vendor/three");
cp("src/acceptance.js", "assets/acceptance.js");
cp("src/style.css", "assets/style.css");
cp("public/favicon.svg", "assets/favicon.svg");
cp("vendor/katex/dist/katex.min.css", "vendor/katex/katex.min.css");
cp("vendor/katex/dist/fonts", "vendor/katex/fonts");
cp(
  "vendor/cytoscape/dist/cytoscape.min.js",
  "vendor/cytoscape/cytoscape.min.js",
);
cp("LICENSE", "LICENSE");
cp("THIRD-PARTY-NOTICES.md", "THIRD-PARTY-NOTICES.md");
cp("vendor/manifest.json", "vendor/manifest.json");
for (const name of ["katex", "marked", "cytoscape", "json-schema"])
  cp(`vendor/${name}/LICENSE`, `vendor/${name}/LICENSE`);
cp("content/figures", "figures");
cp("content/entries", "sources");
const catalogRaw = readOptional("reports/lean-catalog.json", []);
const leanCatalog = Array.isArray(catalogRaw)
  ? catalogRaw
  : catalogRaw.declarations || catalogRaw.entries || [];
const leanGraph = readOptional("reports/lean-dependencies.json", {
  nodes: [],
  edges: [],
  status: "not-generated",
});
const leanAudit = readOptional(
  "reports/lean-audit.json",
  readOptional("reports/lean-verification.json", {}),
);
const leanTrails = readOptional("reports/lean-core-trails.json", []);
const acceptanceRows = readJson("reports/acceptance-catalog.json");
const acceptance = {
  summary: readJson("reports/acceptance-summary.json"),
  candidates: acceptanceRows.map(({statements, compilation, sources, ...row}) => ({
    ...row, declarations: statements.map(d => d.declaration),
  })),
  closures: readJson("reports/core-dependency-closures.json"),
};
if (acceptance.summary.audit_finished_at !== leanAudit.finished_at || acceptance.summary.knowledge_entries !== compiled.length)
  throw Error("Acceptance register is stale. Run python scripts/acceptance.py after auditing Lean.");
const evidence = inspectLeanEvidence(
  ROOT,
  leanCatalog,
  leanGraph,
  leanAudit,
  leanTrails,
);
for (const item of [...leanCatalog, ...leanTrails])
  for (const id of item.knowledge_ids || [])
    if (!titles.has(id))
      evidence.errors.push(
        `Formal evidence references missing knowledge entry: ${id}`,
      );
if (evidence.errors.length) evidence.valid = false;
fs.writeFileSync(
  path.join(ROOT, "reports/evidence-validation.json"),
  JSON.stringify({ ...evidence, checkedAt: new Date().toISOString() }, null, 2),
);
if (!evidence.valid && !partial)
  throw Error(evidence.errors.slice(0, 12).join("\n"));
if (!evidence.valid) {
  warnings.push(...evidence.errors);
  for (const d of leanCatalog) d.status = "stale";
}

const leanFiles = Object.keys(leanAudit.source_sha256 || {})
  .filter((p) => p.endsWith(".lean"))
  .sort()
  .map((p) => ({
    path: p,
    content: fs.readFileSync(path.join(ROOT, "lean", p), "utf8"),
  }));
for (const f of leanFiles) {
  const dest = path.join(out, "sources/lean", f.path);
  fs.mkdirSync(path.dirname(dest), { recursive: true });
  fs.writeFileSync(dest, f.content);
}
for (const e of compiled) {
  const matches = leanCatalog.filter((d) =>
    (d.knowledge_ids || d.knowledgeIds || []).includes(e.id),
  );
  e.formalMappings = [
    ...e.formalMappings,
    ...matches.map((d) => ({
      declaration: d.declaration || d.name,
      coverage: d.coverage || "partial",
      status: d.status || "unverified",
      source: d.source || d.file,
      origin: d.origin,
      role: d.role || "support",
      kind: d.kind,
      summary: d.description || d.summary || d.statement || "",
    })),
  ];
}
const refs = readOptional("content/references/bibliography.json", []);
const graph = knowledgeGraph(entries),
  stats = {
    entries: compiled.length,
    modules: modules.length,
    completeProofs: compiled.filter((e) => e.proofLevel === "complete").length,
    workedExamples: compiled.filter((e) => e.proofLevel === "worked-example")
      .length,
    definitions: compiled.filter((e) => e.kind === "definition").length,
    theorems: compiled.filter((e) => e.kind === "theorem").length,
    figures: allFiles(path.join(ROOT, "content/figures")).filter((p) =>
      p.endsWith(".svg"),
    ).length,
    edges: graph.edges.length,
    formulas: compiled.reduce((s, e) => s + e.formulas, 0),
    hanCharacters: compiled.reduce((s, e) => s + e.hanCharacters, 0),
    leanDeclarations: leanCatalog.length,
    leanVerified: leanCatalog.filter((d) => d.status === "verified").length,
    mappedEntries: compiled.filter((e) =>
      e.formalMappings.some((m) => m.status === "verified"),
    ).length,
  };
const contentHash = hash(
  JSON.stringify({
    entries: compiled.map(({ html, searchText, ...e }) => e),
    modules,
    pathways,
    references: refs,
    graph,
    candidatePlan: readJson("content/acceptance-plan.json"),
  }),
);
const build = {
  version: "0.2.0",
  iteration: "02",
  generatedAt: new Date().toISOString(),
  contentHash,
  partial,
};
const release = readOptional("reports/RELEASE.json", {}),
  quality = {
    valid: checked.valid && mathErrors.length === 0,
    entries: compiled.length,
    errors: [...checked.errors, ...mathErrors],
    warnings: checked.warnings,
  };
const data = {
  build,
  stats,
  modules,
  pathways,
  entries: compiled,
  graph,
  references: refs,
  acceptance,
  lean: {
    catalog: leanCatalog,
    graph: leanGraph,
    audit: leanAudit,
    files: leanFiles,
    trails: leanTrails,
  },
  release,
  quality,
};
fs.writeFileSync(
  path.join(out, "data/atlas.js"),
  `window.TOPOATLAS=${JSON.stringify(data).replace(/</g, "\\u003c")};\n`,
);
fs.writeFileSync(
  path.join(out, "data/concept-graph.json"),
  JSON.stringify(graph, null, 2),
);
fs.writeFileSync(
  path.join(out, "data/knowledge-catalog.json"),
  JSON.stringify(entries, null, 2),
);
fs.writeFileSync(
  path.join(out, "data/lean-catalog.json"),
  JSON.stringify(leanCatalog, null, 2),
);
fs.writeFileSync(
  path.join(out, "data/proof-dependencies.json"),
  JSON.stringify(leanGraph, null, 2),
);
cp("content/entry.schema.json", "data/entry.schema.json");
cp("content/graph.schema.json", "data/graph.schema.json");
cp("content/lean-graph.schema.json", "data/lean-graph.schema.json");
cp("content/lean-catalog.schema.json", "data/lean-catalog.schema.json");
for (const p of allFiles(path.join(ROOT, "reports")).filter(
  (p) =>
    /\.(json|md|txt|log)$/.test(p) &&
    !p.includes("browser-screenshots") &&
    !p.endsWith("-working.log"),
)) {
  const dest = path.join(out, "evidence", path.basename(p));
  fs.copyFileSync(p, dest);
}
const book = (name, es, base = "") =>
  `<!doctype html><html lang="zh-CN" class="reading-document"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>${esc(name)} · TopoAtlas</title><link rel="stylesheet" href="${base}vendor/katex/katex.min.css"><link rel="stylesheet" href="${base}assets/style.css"></head><body class="print-book"><header class="book-cover"><a href="${base}index.html">TopoAtlas · 返回知识图志</a><p class="eyebrow">ALGEBRAIC TOPOLOGY / READING EDITION</p><h1>${esc(name)}</h1><p>定义、自然语言证明与形式化范围说明</p><p class="muted">版本 ${build.version} · ${es.length} 篇条目 · ${build.generatedAt.slice(0, 10)}</p><button onclick="window.print()" class="button">打印 / 保存为 PDF</button></header><nav class="book-contents" aria-label="文档目录"><h2>目录</h2>${es.map((e) => `<p><a href="#article-${e.id}">${esc(e.id)}　${esc(e.title)}</a></p>`).join("")}</nav><main>${es
    .map(
      (e) =>
        `<article class="prose book-article" id="article-${e.id}"><header><p class="eyebrow">${esc(e.id)} / ${esc(modules.find((m) => m.id === e.module).title)}</p><h1>${esc(e.title)}</h1><p>${esc(e.titleEn)}</p><p class="proof-scope">自然语言：${{ complete: "完整证明", outline: "证明纲要", definition: "定义及解释", "worked-example": "完整算例", overview: "理论综述" }[e.proofLevel]}。Lean 对应范围请参阅代码库。</p></header>${e.html
          .replace(/id="section-/g, `id="${e.id}-section-`)
          .replace(
            /href="#\/entry\/([A-Z]+-\d+)"/g,
            (_, id) =>
              `href="${es.some((item) => item.id === id) ? "" : base + "reading.html"}#article-${id}"`,
          )
          .replace(/src="figures\//g, `src="${base}figures/`)}</article>`,
    )
    .join(
      "",
    )}</main><footer>TopoAtlas · 原创中文讲解。参考文献与引用范围见各条目。机器验证状态仅以当前版本的审核记录为准。</footer></body></html>`;
fs.writeFileSync(
  path.join(out, "reading.html"),
  book("代数拓扑知识图志 · 完整阅读版", compiled),
);
for (const m of modules)
  fs.writeFileSync(
    path.join(out, "volumes", `${m.id}.html`),
    book(
      `第 ${m.number} 卷 · ${m.title}`,
      compiled.filter((e) => e.module === m.id),
      "../",
    ),
  );
const report = {
  ...build,
  stats,
  valid: checked.valid && mathErrors.length === 0 && evidence.valid,
  evidenceValid: evidence.valid,
  errors: checked.errors,
  mathErrors,
  warnings: [...checked.warnings, ...warnings],
  buildMilliseconds: Date.now() - started,
};
const guide = studentGuide(ROOT);
fs.writeFileSync(path.join(out, "guide.html"), guide.html);
fs.mkdirSync(path.join(out, "docs"), { recursive: true });
for (const [source, target] of GUIDE_DOCUMENTS) cp(source, target);
fs.writeFileSync(
  path.join(out, "evidence/build-report.json"),
  JSON.stringify(report, null, 2),
);
// Windows can briefly hold a directory while the running site serves a file.
async function renameOutput(source, destination) {
  for (let attempt = 0; ; attempt++) {
    try {
      await fs.promises.rename(source, destination);
      return;
    } catch (error) {
      if (process.platform !== "win32" || !["EPERM", "EBUSY", "EACCES"].includes(error.code) || attempt >= 9)
        throw error;
      await new Promise(resolve => setTimeout(resolve, 100 * (attempt + 1)));
    }
  }
}
const previous = path.join(ROOT, ".dist-previous");
if (fs.existsSync(previous)) fs.rmSync(previous, cleanupOptions);
if (fs.existsSync(finalOut)) await renameOutput(finalOut, previous);
try {
  await renameOutput(out, finalOut);
} catch (error) {
  if (fs.existsSync(previous)) await renameOutput(previous, finalOut);
  throw error;
}
fs.writeFileSync(path.join(ROOT, "reports/build-report.json"), JSON.stringify(report, null, 2));
if (fs.existsSync(previous)) fs.rmSync(previous, cleanupOptions);
console.log(
  `TopoAtlas ${build.version} built in ${report.buildMilliseconds} ms.`,
);
console.log(
  `${stats.entries} entries · ${stats.completeProofs} complete natural-language proofs · ${stats.figures} figures · ${stats.formulas} formulas · ${stats.leanVerified} verified Lean declarations`,
);
if (partial)
  console.log("Development build: unresolved references may remain.");
