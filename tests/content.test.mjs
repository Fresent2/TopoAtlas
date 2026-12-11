import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import {
  renderMarkdown,
  checkGraph,
  loadEntries,
  readJson,
  ROOT,
  allFiles,
} from "../scripts/lib.mjs";

test("Display and inline mathematics render to accessible KaTeX and MathML", () => {
  const r = renderMarkdown(
    "## 一个定理\n\n若 $d^2=0$，则\n\n$$\nH_n=\\ker d_n/\\operatorname{im}d_{n+1}.\n$$\n",
  );
  assert.equal(r.mathErrors.length, 0);
  assert.equal(r.mathFormulas.length, 2);
  assert.match(r.html, /<math /);
  assert.match(r.html, /katex-display/);
});
test("Markdown code fences remain literal even when they contain math delimiters", () => {
  const r = renderMarkdown("```lean\n-- $x$ and \\[x+y\\]\n#check Nat\n```\n");
  assert.equal(r.mathFormulas.length, 0);
  assert.match(r.html, /\\\[x\+y\\\]/);
});
test("Bad mathematical source is reported instead of receiving a green status", () => {
  const r = renderMarkdown("$$\n\\notARealCommand{x}\n$$\n", {
    id: "TEST-001",
  });
  assert.equal(r.mathErrors.length, 1);
  assert.equal(r.mathErrors[0].entry, "TEST-001");
  assert.match(r.html, /math-error/);
});
test("Repeated headings get distinct targets and knowledge links retain IDs", () => {
  const r = renderMarkdown(
    "## 证明\n[[HOM-003|链同伦不变性]]\n\n## 证明\n细节。",
  );
  assert.deepEqual(
    r.toc.map((h) => h.id),
    ["section-1", "section-2"],
  );
  assert.match(r.html, /href="#\/entry\/HOM-003"/);
  assert.match(r.html, /data-knowledge="HOM-003"/);
});
test("Prerequisite validation rejects missing endpoints and actual cycles", () => {
  const nodes = ["A", "B", "C"].map((id) => ({ id }));
  assert.equal(
    checkGraph({
      nodes,
      edges: [
        { source: "A", target: "B" },
        { source: "B", target: "C" },
      ],
    }).length,
    0,
  );
  assert.equal(
    checkGraph({ nodes, edges: [{ source: "A", target: "Z" }] }).some((e) =>
      e.includes("Missing"),
    ),
    true,
  );
  assert.equal(
    checkGraph({
      nodes,
      edges: [
        { source: "A", target: "B" },
        { source: "B", target: "A" },
      ],
    }).some((e) => e.includes("cycle")),
    true,
  );
});
test("All configured reading routes refer to real knowledge entries without duplicate steps", () => {
  const ids = new Set(loadEntries().map((e) => e.id));
  for (const p of readJson("content/pathways.json")) {
    assert.equal(new Set(p.entries).size, p.entries.length, p.id);
    for (const id of p.entries)
      assert.equal(ids.has(id), true, `${p.id}: ${id}`);
  }
});
test("Bibliography metadata resolves every cited source ID", () => {
  const refs = new Set(
    readJson("content/references/bibliography.json").map((r) => r.id),
  );
  for (const e of loadEntries())
    for (const s of e.sources)
      assert.equal(refs.has(s.id), true, `${e.id}: ${s.id}`);
});
test("Offline index uses local runtime assets and a complete no-script reading option", () => {
  const html = fs.readFileSync(`${ROOT}/src/index.html`, "utf8");
  assert.doesNotMatch(html, /<script[^>]+src=["']https?:/i);
  assert.match(html, /reading\.html/);
  assert.match(html, /assets\/core\.js/);
  assert.doesNotMatch(html, /<script[^>]+type=["']module/);
});
test("Every lazy SVG reserves its actual ratio without inspecting paths outside authored figures", () => {
  const figures = allFiles(path.join(ROOT, "content/figures")).filter((file) =>
    file.endsWith(".svg"),
  );
  assert.ok(figures.length > 0);
  for (const file of figures) {
    const svg = fs.readFileSync(file, "utf8"),
      viewBox = svg.match(/\bviewBox=["']([^"']+)["']/)?.[1].trim().split(/[\s,]+/).map(Number),
      src = path.relative(path.join(ROOT, "content"), file).split(path.sep).join("/"),
      html = renderMarkdown(`![比例 \" & <](${src})`).html,
      img = html.match(/<img\b[^>]*>/)?.[0];
    assert.equal(viewBox?.length, 4, src);
    assert.ok(img, src);
    assert.match(img, new RegExp(`width="${Math.max(1, Math.round(viewBox[2]))}"`), src);
    assert.match(img, new RegExp(`height="${Math.max(1, Math.round(viewBox[3]))}"`), src);
    assert.ok(img.includes(`aspect-ratio: ${viewBox[2]} / ${viewBox[3]}`), src);
    assert.match(img, /loading="lazy"/, src);
    assert.match(img, /&quot; &amp; &lt;/, src);
  }
  for (const src of ["figures/../../public/favicon.svg", "https://example.invalid/figure.svg"]) {
    const img = renderMarkdown(`![outside](${src})`).html.match(/<img\b[^>]*>/)?.[0];
    assert.ok(img);
    assert.doesNotMatch(img, /\b(?:width|height)=|aspect-ratio:/);
  }
});
