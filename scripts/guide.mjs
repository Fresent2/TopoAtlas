import fs from "node:fs";
import path from "node:path";
import { renderMarkdown, esc } from "./lib.mjs";

export const GUIDE_DOCUMENTS = [
  ["README.md", "docs/README.md"],
  ["docs/USER-GUIDE.md", "docs/USER-GUIDE.md"],
  ["docs/LEAN-QUICKSTART.md", "docs/LEAN-QUICKSTART.md"],
  ["docs/LEAN-SCOPE.md", "docs/LEAN-SCOPE.md"],
  ...["ITERATION-02-MATHEMATICAL-RESULTS", "FORMALIZATION-ACCEPTANCE", "LEAN-CORE-STATEMENTS",
    "MATHEMATICAL-COMPARISONS", "RELEASE-NOTES", "QA", "TEACHING-PILOT"].map(name =>
    [`docs/${name}.md`, `docs/${name}.md`]),
  ["NEXT-ITERATION-PROMPT.md", "docs/NEXT-ITERATION-PROMPT.md"],
];

/** Build a readable guide from the same maintained document shipped in docs/. */
export function studentGuide(root) {
  const markdown = fs.readFileSync(
    path.join(root, "docs/USER-GUIDE.md"),
    "utf8",
  );
  const rendered = renderMarkdown(markdown.replace(/^# [^\n]+\n/, ""), {
    id: "student-guide",
  });
  if (rendered.mathErrors.length)
    throw Error("The student guide contains invalid mathematics");
  const replacements = new Map([
    ["../README.md", "docs/README.md"],
    ["../lean/TopoAtlas/Cohomology", "index.html#/lean?module=cohomology"],
    ["LEAN-QUICKSTART.md", "docs/LEAN-QUICKSTART.md"],
    ["LEAN-SCOPE.md", "docs/LEAN-SCOPE.md"],
  ]);
  const body = rendered.html.replace(/href="([^"]+)"/g, (match, target) =>
    replacements.has(target)
      ? `href="${esc(replacements.get(target))}"`
      : match,
  );
  const toc = rendered.toc.filter((item) => item.level === 2);
  const html = `<!doctype html>
<html lang="zh-CN" class="reading-document">
<head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>学生使用指南 · TopoAtlas</title>
<link rel="stylesheet" href="vendor/katex/katex.min.css"><link rel="stylesheet" href="assets/style.css"></head>
<body class="print-book guide-page">
<header class="book-cover"><a href="index.html">TopoAtlas · 返回知识图志</a>
<p class="eyebrow">START READING / FOLLOW A PROOF</p>
<h1>从一篇条目，走到一条证明。</h1>
<p>20分钟熟悉图志，90分钟沿着一个有限模型深入研读。</p>
<div class="guide-shortcuts"><a class="button primary" href="index.html#/entry/COH-017">打开主算例</a><a class="button" href="index.html#/formal/intersection-pairing">沿证明阅读</a><a class="button" href="docs/USER-GUIDE.md" download>下载文字指南</a></div>
</header>
<nav class="book-contents" aria-label="指南目录"><h2>按自己的目标开始</h2>${toc.map((item) => `<p><a href="#${esc(item.id)}">${esc(item.title)}</a></p>`).join("")}</nav>
<main><article class="prose book-article">${body}</article></main>
<footer>TopoAtlas · 学习安排与自测材料。具体时间为建议；不作为真实参与者试用记录。<a href="index.html">返回图志</a></footer>
</body></html>\n`;
  return { html, markdown, toc, mathFormulas: rendered.mathFormulas.length };
}
