import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";
import { Marked } from "../vendor/marked/lib/marked.esm.js";
import katex from "../vendor/katex/dist/katex.mjs";
import { Validator } from "../vendor/json-schema/dist/esm/index.js";
export const ROOT = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "..",
);
export const readJson = (p) =>
  JSON.parse(fs.readFileSync(path.resolve(ROOT, p), "utf8"));
export const hash = (text) =>
  crypto.createHash("sha256").update(text).digest("hex");
export const esc = (s) =>
  String(s ?? "").replace(
    /[&<>"']/g,
    (c) =>
      ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[
        c
      ],
  );
export function allFiles(dir) {
  if (!fs.existsSync(dir)) return [];
  return fs
    .readdirSync(dir, { withFileTypes: true })
    .flatMap((e) =>
      e.isDirectory()
        ? allFiles(path.join(dir, e.name))
        : [path.join(dir, e.name)],
    )
    .sort();
}
export function loadEntries() {
  const files = allFiles(path.join(ROOT, "content/catalog")).filter((p) =>
    p.endsWith(".json"),
  );
  const entries = files.flatMap((f) => {
    const v = JSON.parse(fs.readFileSync(f, "utf8"));
    if (!Array.isArray(v)) throw Error(`${f}: expected catalog array`);
    return v;
  });
  const order = readJson("content/modules.json").map((x) => x.id);
  return entries.sort(
    (a, b) =>
      order.indexOf(a.module) - order.indexOf(b.module) ||
      a.order - b.order ||
      a.id.localeCompare(b.id),
  );
}
export function knowledgeGraph(entries) {
  const ids = new Set(entries.map(x => x.id));
  const semantic = readJson("content/relations.json").filter(r => ids.has(r.source) && ids.has(r.target));
  return {
    schemaVersion: 1,
    provenance: "editorial-mathematical-relations",
    nodes: entries.map(({ id, title, module, kind }) => ({
      id,
      title,
      module,
      kind,
    })),
    edges: entries.flatMap((e) =>
      e.prerequisites.map((p) => ({
        source: p,
        target: e.id,
        type: "prerequisite",
        evidence: `content/catalog → ${e.id}.prerequisites`,
      })),
    ).concat(semantic),
  };
}
export function checkGraph(graph) {
  const ids = new Set(graph.nodes.map((n) => n.id)),
    errors = [];
  const out = new Map([...ids].map((id) => [id, []]));
  for (const e of graph.edges) {
    if (!ids.has(e.source) || !ids.has(e.target))
      errors.push(`Missing graph endpoint ${e.source} → ${e.target}`);
    else if ((e.type ?? "prerequisite") === "prerequisite") out.get(e.source).push(e.target);
    if (e.source === e.target) errors.push(`Self dependency ${e.source}`);
  }
  const active = new Set(),
    done = new Set();
  function visit(id, trail) {
    if (active.has(id)) {
      errors.push(`Prerequisite cycle: ${[...trail, id].join(" → ")}`);
      return;
    }
    if (done.has(id)) return;
    active.add(id);
    for (const next of out.get(id) || []) visit(next, [...trail, id]);
    active.delete(id);
    done.add(id);
  }
  for (const id of ids) visit(id, []);
  return errors;
}
export function validateCatalog(entries, { partial = false } = {}) {
  const validator = new Validator(readJson("content/entry.schema.json"));
  const errors = [],
    warnings = [],
    ids = new Set();
  for (const e of entries) {
    if (ids.has(e.id)) errors.push(`Duplicate ID ${e.id}`);
    ids.add(e.id);
    const v = validator.validate(e);
    if (!v.valid)
      for (const x of v.errors)
        errors.push(`${e.id}: ${x.instanceLocation} ${x.error}`);
    const p = path.join(ROOT, "content/entries", `${e.id}.md`);
    if (!fs.existsSync(p)) {
      errors.push(`${e.id}: missing Markdown`);
      continue;
    }
    const md = fs.readFileSync(p, "utf8");
    if (md.length < 450) warnings.push(`${e.id}: article under 450 characters`);
    for (const m of md.matchAll(/!\[[^\]]*\]\((figures\/[^)]+)\)/g))
      if (!fs.existsSync(path.join(ROOT, "content", m[1])))
        errors.push(`${e.id}: missing image ${m[1]}`);
    if (/<script\b|javascript:|\bonerror\s*=/i.test(md))
      errors.push(`${e.id}: unsafe embedded HTML`);
    if (!/##\s/.test(md)) warnings.push(`${e.id}: missing section structure`);
  }
  for (const e of entries) {
    for (const id of [...e.prerequisites, ...e.related])
      if (!ids.has(id))
        (partial ? warnings : errors).push(
          `${e.id}: unresolved relation ${id}`,
        );
    const p = path.join(ROOT, "content/entries", `${e.id}.md`);
    if (!fs.existsSync(p)) continue;
    for (const m of fs
      .readFileSync(p, "utf8")
      .matchAll(/\[\[([A-Z]+-\d+)(?:\|[^\]]*)?\]\]/g))
      if (!ids.has(m[1]))
        (partial ? warnings : errors).push(`${e.id}: unresolved link ${m[1]}`);
  }
  const graph = knowledgeGraph(entries),
    gv = new Validator(readJson("content/graph.schema.json")).validate(graph);
  if (!gv.valid)
    errors.push(...gv.errors.map((x) => `Graph schema: ${x.error}`));
  if (!partial) {
    errors.push(...checkGraph(graph));
    for (const r of readJson("content/relations.json")) {
      if (!ids.has(r.source) || !ids.has(r.target)) errors.push("Unknown semantic endpoint " + r.source + " → " + r.target);
    }
  }
  return {
    valid: errors.length === 0,
    entries: entries.length,
    errors,
    warnings,
    graph,
  };
}
function localSvgSize(src) {
  // Supply the ratio before a lazy image is fetched. Only inspect files inside
  // the authored figures directory; neither remote URLs nor escaped paths are
  // read by the renderer.
  const clean = src.split(/[?#]/, 1)[0];
  if (!clean.startsWith("figures/") || !/\.svg$/i.test(clean)) return "";
  const base = path.resolve(ROOT, "content/figures"),
    file = path.resolve(ROOT, "content", clean);
  if (!file.startsWith(base + path.sep) || !fs.existsSync(file)) return "";
  const realBase = fs.realpathSync(base),
    realFile = fs.realpathSync(file);
  if (!realFile.startsWith(realBase + path.sep)) return "";
  const opening = fs.readFileSync(realFile, "utf8").match(/<svg\b[^>]*>/i)?.[0],
    viewBox = opening?.match(/\bviewBox\s*=\s*(["'])([^"']+)\1/i)?.[2],
    values = viewBox
      ?.trim()
      .split(/[\s,]+/)
      .map(Number);
  if (
    values?.length !== 4 ||
    !values.every(Number.isFinite) ||
    values[2] <= 0 ||
    values[3] <= 0
  )
    return "";
  const [, , width, height] = values;
  // HTML dimension attributes are integers. The explicit ratio also preserves
  // an exact non-integer viewBox if a future illustration uses one.
  return ` width="${esc(Math.max(1, Math.round(width)))}" height="${esc(Math.max(1, Math.round(height)))}" style="aspect-ratio: ${esc(width)} / ${esc(height)}"`;
}

export function renderMarkdown(
  md,
  { id = "document", titles = new Map() } = {},
) {
  const toc = [],
    mathErrors = [],
    mathFormulas = [];
  let n = 0;
  const math = (tex, display) => {
    mathFormulas.push({ tex, display });
    try {
      return katex.renderToString(tex, {
        displayMode: display,
        throwOnError: true,
        strict: "ignore",
        trust: false,
        output: "htmlAndMathml",
        macros: {
          "\\Z": "\\mathbb{Z}",
          "\\R": "\\mathbb{R}",
          "\\C": "\\mathbb{C}",
          "\\N": "\\mathbb{N}",
          "\\Q": "\\mathbb{Q}",
          "\\F": "\\mathbb{F}",
          "\\id": "\\operatorname{id}",
          "\\im": "\\operatorname{im}",
          "\\coker": "\\operatorname{coker}",
          "\\Hom": "\\operatorname{Hom}",
          "\\Ext": "\\operatorname{Ext}",
          "\\Tor": "\\operatorname{Tor}",
        },
      });
    } catch (e) {
      mathErrors.push({ entry: id, tex, error: e.message });
      return `<code class="math-error" title="${esc(e.message)}">${esc(tex)}</code>`;
    }
  };
  const parser = new Marked({
    gfm: true,
    breaks: false,
    renderer: {
      heading(token) {
        const text = this.parser.parseInline(token.tokens),
          hid = `section-${++n}`;
        toc.push({
          id: hid,
          level: token.depth,
          title: token.text.replace(/[$*`]/g, ""),
        });
        return `<h${token.depth} id="${hid}" tabindex="-1">${text}</h${token.depth}>\n`;
      },
      image(token) {
        let src = token.href.replace(/^\.\.\/figures\//, "figures/");
        return `<figure class="math-figure"><img src="${esc(src)}" alt="${esc(token.text)}"${localSvgSize(src)} loading="lazy"><figcaption>${esc(token.text)}</figcaption></figure>`;
      },
      link(token) {
        const href = token.href;
        return `<a href="${esc(href)}"${/^https?:/.test(href) ? ' target="_blank" rel="noopener noreferrer"' : ""}>${this.parser.parseInline(token.tokens)}</a>`;
      },
    },
  });
  parser.use({
    extensions: [
      {
        name: "mathBlock",
        level: "block",
        start(src) {
          const a = [src.indexOf("$$"), src.indexOf("\\[")].filter(
            (i) => i >= 0,
          );
          return a.length ? Math.min(...a) : undefined;
        },
        tokenizer(src) {
          const m =
            /^\$\$[ \t]*\n?([\s\S]*?)\n?\$\$(?:[ \t]*\n|$)/.exec(src) ||
            /^\\\[[ \t]*\n?([\s\S]*?)\n?\\\](?:[ \t]*\n|$)/.exec(src);
          if (m) return { type: "mathBlock", raw: m[0], text: m[1].trim() };
        },
        renderer(t) {
          return `<div class="math-display">${math(t.text, true)}</div>\n`;
        },
      },
      {
        name: "mathInline",
        level: "inline",
        start(src) {
          const m = src.match(/\$(?!\$)|\\\(/);
          return m ? m.index : undefined;
        },
        tokenizer(src) {
          const m =
            /^\$(?!\$)((?:\\.|[^$\\\n])+?)\$(?!\$)/.exec(src) ||
            /^\\\(([\s\S]+?)\\\)/.exec(src);
          if (m) return { type: "mathInline", raw: m[0], text: m[1] };
        },
        renderer(t) {
          return math(t.text, false);
        },
      },
      {
        name: "knowledgeLink",
        level: "inline",
        start(src) {
          return src.indexOf("[[");
        },
        tokenizer(src) {
          const m = /^\[\[([A-Z]+-\d+)(?:\|([^\]]+))?\]\]/.exec(src);
          if (m)
            return {
              type: "knowledgeLink",
              raw: m[0],
              id: m[1],
              text: m[2] || titles.get(m[1]) || m[1],
            };
        },
        renderer(t) {
          return `<a class="knowledge-link" href="#/entry/${esc(t.id)}" data-knowledge="${esc(t.id)}" title="${esc(t.id)}">${esc(t.text)}</a>`;
        },
      },
    ],
  });
  const html = parser.parse(md);
  return { html, toc, mathErrors, mathFormulas };
}
