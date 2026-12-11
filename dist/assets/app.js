/* TopoAtlas: local-first knowledge reading, citations and proof evidence. */
(() => {
  "use strict";
  const D = window.TOPOATLAS;
  if (!D) {
    document.getElementById("app").innerHTML =
      '<div class="error-panel"><h1>知识数据尚未载入</h1><p>请保留压缩包内的完整目录，并打开 dist/index.html；修改源码后执行 npm run build。</p></div>';
    return;
  }
  const $ = (s, root = document) => root.querySelector(s),
    $$ = (s, root = document) => [...root.querySelectorAll(s)];
  const e = (s) =>
    String(s ?? "").replace(
      /[&<>"']/g,
      (c) =>
        ({
          "&": "&amp;",
          "<": "&lt;",
          ">": "&gt;",
          '"': "&quot;",
          "'": "&#39;",
        })[c],
    );
  const byId = new Map(D.entries.map((x) => [x.id, x]));
  const byModule = new Map(D.modules.map((x) => [x.id, x]));
  const kinds = {
    definition: "定义",
    theorem: "定理与引理",
    example: "例子与计算",
    guide: "专题导读",
  };
  const proofNames = {
    complete: "完整证明",
    outline: "证明纲要",
    definition: "定义与解释",
    "worked-example": "完整算例",
    overview: "理论综述",
  };
  const coverageNames = {
    exact: "精确对应",
    equivalent: "已证等价模型",
    "special-case": "特殊情形",
    special_case: "特殊情形",
    conditional: "附加假设",
    partial: "部分引理",
    unformalized: "尚未形式化",
    "algebraic-model": "代数模型",
  };
  const relationNames = {
    prerequisite: "定理前置", subtype: "概念从属", definition: "定义依赖", generalization: "数学推广",
    specialization: "特殊情形", equivalence: "等价构造", duality: "对偶", application: "应用",
    counterexample: "反例", "model-comparison": "模型比较", history: "历史发展",
  };
  const originNames = {
    "project-new": "项目实现",
    project_new: "项目实现",
    "mathlib-reuse": "mathlib 复用",
    mathlib_reuse: "mathlib 复用",
    mathlib: "mathlib 复用",
    project: "项目证明",
    "project-proof": "项目证明",
  };
  const state = {
    route: null,
    tab: "text",
    articleFormalView: "core",
    graph: null,
    graphMode: "concept",
    graphModule: "all",
    graphFocus: null,
    graphExternal: false,
    graphEdgeKind: "all",
    graphHops: 1,
    searchFocus: null,
    library: { q: "", module: "all", kind: "all", proof: "all", formal: "all" },
    lean: { q: "", module: "all", kind: "all", selected: null },
    readerObserver: null,
    noteTimer: null,
  };
  const storage = {
    get(key, fallback) {
      try {
        return JSON.parse(localStorage.getItem(`topoatlas.${key}`)) ?? fallback;
      } catch {
        return fallback;
      }
    },
    set(key, val) {
      try {
        localStorage.setItem(`topoatlas.${key}`, JSON.stringify(val));
        return true;
      } catch {
        return false;
      }
    },
  };
  let notebook = storage.get("notebook", {
    version: 1,
    bookmarks: [],
    read: [],
    notes: {},
    recent: [],
  });
  if (!notebook || typeof notebook !== "object") notebook = {};
  for (const k of ["bookmarks", "read", "recent"])
    if (!Array.isArray(notebook[k])) notebook[k] = [];
  if (!notebook.notes || typeof notebook.notes !== "object")
    notebook.notes = {};
  let readSize = Number(storage.get("readSize", 17));
  document.documentElement.style.setProperty(
    "--read-size",
    `${Math.min(23, Math.max(15, readSize))}px`,
  );
  const paths = {
    home: '<rect x="3" y="3" width="7" height="7" rx="1.5"/><rect x="14" y="3" width="7" height="7" rx="1.5"/><rect x="3" y="14" width="7" height="7" rx="1.5"/><rect x="14" y="14" width="7" height="7" rx="1.5"/>',
    book: '<path d="M12 6v15M12 6C9 3 5 3 2 4v15c4-1 7-1 10 2 3-3 6-3 10-2V4c-3-1-7-1-10 2Z"/>',
    graph:
      '<circle cx="12" cy="5" r="3"/><circle cx="5" cy="19" r="3"/><circle cx="19" cy="19" r="3"/><path d="m10.5 7.5-4 8.5M13.5 7.5l4 8.5M8 19h8"/>',
    code: '<path d="m8 6-6 6 6 6m8-12 6 6-6 6M14 3l-4 18"/>',
    route:
      '<circle cx="5" cy="5" r="2"/><circle cx="19" cy="19" r="2"/><path d="M7 5h10a4 4 0 0 1 0 8H7a3 3 0 0 0 0 6h10"/>',
    library: '<path d="M4 3v18M8 3v18M12 5v16m4-18 5 17"/>',
    bookmark: '<path d="M6 3h12v18l-6-4-6 4V3Z"/>',
    shield:
      '<path d="m12 2 8 3v7c0 5-8 10-8 10S4 17 4 12V5l8-3Z"/><path d="m8 11 3 3 5-6"/>',
    search: '<circle cx="10.5" cy="10.5" r="7"/><path d="m16 16 5 5"/>',
    sun: '<circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.4 1.4m11.2 11.2L19 19M5 19l1.4-1.4M17.6 6.4 19 5"/>',
    moon: '<path d="M20.9 13A9 9 0 0 1 11 3.1 9 9 0 1 0 20.9 13Z"/>',
    menu: '<path d="M4 6h16M4 12h16M4 18h16"/>',
    close: '<path d="m5 5 14 14M19 5 5 19"/>',
    check: '<path d="m4 12 5 5L20 6"/>',
    copy: '<rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 8V3H3v13h5"/>',
    download: '<path d="M12 3v12m-5-5 5 5 5-5M4 16v5h16v-5"/>',
    print:
      '<path d="M6 9V3h12v6M6 17H3V9h18v8h-3"/><rect x="6" y="14" width="12" height="7"/><path d="M17 11h1"/>',
    info: '<circle cx="12" cy="12" r="9"/><path d="M12 11v6m0-10v.5"/>',
    clock: '<circle cx="12" cy="12" r="9"/><path d="M12 7v5l4 2"/>',
    file: '<path d="M5 2h9l5 5v15H5V2Z"/><path d="M14 2v6h5M8 12h8M8 16h8"/>',
    plus: '<path d="M12 5v14M5 12h14"/>',
    minus: '<path d="M5 12h14"/>',
    play: '<path d="m7 4 13 8-13 8Z"/>',
    pause: '<path d="M8 5v14M16 5v14" stroke-width="3"/>',
    reset: '<path d="M3 11a9 9 0 1 1 2.5 7M3 4v7h7"/>',
    fit: '<path d="M3 8V3h5m8 0h5v5M3 16v5h5m8 0h5v-5"/>',
    leaf: '<path d="M20 3C3 2 2 10 5 16s15 5 15-13ZM4 21 15 9"/>',
    external: '<path d="M14 3h7v7M21 3 10 14M11 3H3v18h18v-8"/>',
    edit: '<path d="m15 4 5 5M3 21l5-1L21 7l-5-5L3 15v6Z"/>',
  };
  const icon = (name, cls = "") =>
    `<svg class="icon ${cls}" viewBox="0 0 24 24" aria-hidden="true">${paths[name] || paths.file}</svg>`;
  const bookmarkCount = () =>
    notebook.bookmarks.filter((id) => byId.has(id)).length;
  const verifiedMappings = (x) =>
    (x.formalMappings || []).filter((m) => m.status === "verified");
  const Core = globalThis.TopoAtlasCore,
    normalize = Core.normalize;
  function search(q, limit = 1000) {
    return Core.search(D.entries, q, limit);
  }
  const notify = (s) => {
    const t = $("#toast");
    t.textContent = s;
    t.classList.add("show");
    clearTimeout(notify.timer);
    notify.timer = setTimeout(() => t.classList.remove("show"), 2600);
  };
  function saveNotebook() {
    if (!storage.set("notebook", notebook))
      notify("浏览器未允许保存；可使用导出笔记保留记录。");
  }
  function parseRoute() {
    const h = location.hash.slice(1) || "/";
    const [p, q = ""] = h.split("?");
    return {
      path: p.split("/").filter(Boolean),
      query: new URLSearchParams(q),
      raw: h,
    };
  }
  function routeUrl(name, id = "", query = "") {
    return `#/${name}${id ? "/" + encodeURIComponent(id) : ""}${query ? "?" + query : ""}`;
  }
  function sidebar(active) {
    const nav = [
      ["", "home", "总览"],
      ["library", "book", "知识目录"],
      ["graph", "graph", "知识图谱"],
      ["lean", "code", "Lean 定理库"],
      ["acceptance", "shield", "形式化验收"],
      ["paths", "route", "研读路线"],
    ];
    return `<aside class="app-sidebar" id="sidebar" aria-label="主导航"><a href="#/" class="brand"><svg class="brand-mark" viewBox="0 0 36 42" aria-hidden="true"><path d="M4 36 18 6l14 30M10 24h16" fill="none" stroke="currentColor" stroke-width="1.6"/><circle cx="18" cy="6" r="3" fill="currentColor"/><circle cx="4" cy="36" r="3" fill="currentColor"/><circle cx="32" cy="36" r="3" fill="currentColor"/></svg><div><div class="brand-name">Topo<span>Atlas</span></div><div class="brand-sub">代数拓扑知识图志</div></div></a><div class="sidebar-scroll"><nav class="nav-list">${nav.map(([id, i, t]) => `<a class="nav-link ${active === id ? "active" : ""}" href="#/${id}" ${active === id ? 'aria-current="page"' : ""}>${icon(i)}<span>${t}</span></a>`).join("")}</nav><div class="nav-title">六卷知识</div><nav class="nav-list">${D.modules.map((m) => `<a class="nav-link ${active === m.id ? "active" : ""}" href="#/volume/${m.id}"><span class="nav-number" style="color:${m.color}">${m.number}</span><span>${m.title}</span><span class="mini-count">${D.entries.filter((x) => x.module === m.id).length}</span></a>`).join("")}</nav><div class="nav-title">资料与记录</div><nav class="nav-list"><a class="nav-link ${active === "references" ? "active" : ""}" href="#/references">${icon("library")}<span>参考文献</span></a><a class="nav-link ${active === "notebook" ? "active" : ""}" href="#/notebook">${icon("bookmark")}<span>我的阅读</span><span class="mini-count">${bookmarkCount()}</span></a><a class="nav-link ${active === "quality" ? "active" : ""}" href="#/quality">${icon("shield")}<span>版本与核验</span></a></nav></div><div class="sidebar-foot"><a href="guide.html" target="_blank">${icon("info")}使用指南</a><a href="reading.html" target="_blank">${icon("file")}完整阅读版</a><div class="edition">EDITION ${e(D.build.iteration)} · v${D.build.version}</div></div></aside>`;
  }
  function shell(content, { active = "", crumb = "总览", wide = false } = {}) {
    $("#app").innerHTML =
      `${sidebar(active)}<div class="app-frame"><header class="app-topbar"><button class="icon-button mobile-menu" data-action="menu" aria-label="打开导航">${icon("menu")}</button><div class="breadcrumbs"><a href="#/">知识图志</a><span class="sep">/</span><strong>${e(crumb)}</strong></div><div class="top-actions"><button class="search-trigger" data-action="search" aria-label="搜索知识库（Ctrl K）">${icon("search")}<span>搜索定义、定理、证明</span><kbd>⌘ K</kbd></button><button class="icon-button" data-action="theme" aria-label="切换明暗主题">${icon(document.documentElement.dataset.theme === "dark" ? "sun" : "moon")}</button></div></header><main id="main" class="main ${wide ? "wide" : ""}" tabindex="-1">${content}</main><footer class="page-footer"><span>TopoAtlas · 代数拓扑知识图志</span><span>自然语言与机器证明，对应范围可查。 <a href="#/quality">查看构建记录</a></span></footer></div>`;
    document.title = `${crumb === "总览" ? "TopoAtlas · 代数拓扑知识图志" : crumb + " · TopoAtlas"}`;
  }
  const badgeProof = (x) =>
    `<span class="badge ${x.proofLevel === "complete" ? "green" : x.proofLevel === "outline" ? "gold" : ""}">${proofNames[x.proofLevel] || e(x.proofLevel)}</span>`;
  function entryRow(x) {
    return `<a class="entry-row" href="#/entry/${x.id}"><div class="entry-id">${x.id}</div><div><h3>${e(x.title)}</h3><div class="entry-en">${e(x.titleEn)}</div><p>${e(x.summary)}</p></div><div class="row-meta">${badgeProof(x)}${verifiedMappings(x).length ? '<span class="badge blue">有关联 Lean 声明</span>' : ""}<span>${e(byModule.get(x.module)?.title)} · ${x.readMinutes} 分钟</span></div></a>`;
  }
  function volumeCard(m) {
    const es = D.entries.filter((x) => x.module === m.id);
    return `<a href="#/volume/${m.id}" class="volume-card" style="--module-color:${m.color}"><div class="volume-top"><span class="volume-index">${m.number}</span><span class="volume-subtitle">${e(m.titleEn.toUpperCase())}</span></div><h3>${e(m.title)}</h3><p>${e(m.description)}</p><footer><span><strong>${es.length}</strong> 篇条目</span><span>${es.filter((x) => x.proofLevel === "complete").length} 篇完整证明</span></footer></a>`;
  }
  function heroArt() {
    return `<div class="hero-art" aria-label="边界包含于循环，循环的商给出同调；同次上同调与同调有评价配对"><svg viewBox="0 0 450 255" role="img"><title>同调商与同次评价配对</title><defs><pattern id="dots" width="17" height="17" patternUnits="userSpaceOnUse"><circle cx="1" cy="1" r=".65" fill="currentColor" opacity=".10"/></pattern></defs><rect width="450" height="255" fill="url(#dots)"/><g class="diagram-line" fill="none" stroke-width="1.2"><path d="M100 78h65m-6-5 6 5-6 5M260 78h65m-6-5 6 5-6 5"/><path d="M110 75q-5-5-8 0v6"/></g><g class="formula" text-anchor="middle"><rect class="pill" x="24" y="55" width="76" height="46" rx="8"/><text x="62" y="84" font-size="24">Bₙ</text><rect class="pill" x="169" y="55" width="88" height="46" rx="8"/><text x="213" y="84" font-size="24">Zₙ</text><rect class="pill" x="329" y="55" width="88" height="46" rx="8"/><text x="373" y="84" font-size="24">Hₙ</text><text x="137" y="50" font-size="13">包含</text><text x="292" y="50" font-size="13">取商</text><text x="225" y="177" font-size="23">Hⁿ(X; R) × Hₙ(X; R) → R</text></g><g class="caption" text-anchor="middle"><text x="62" y="127">边界</text><text x="213" y="127">循环</text><text x="373" y="127">同调类</text><text x="225" y="213">同一次数上的评价配对</text><text x="225" y="25">∂² = 0　⇒　Bₙ ⊆ Zₙ</text></g></svg><div class="hero-art-label">DEFINITIONS · PROOFS · FORMALIZATION</div></div>`;
  }
  function home() {
    const featured = [
      "FND-008",
      "HOM-003",
      "COH-006",
      "HTP-010",
      "CHR-005",
      "DUA-005",
    ]
      .map((id) => byId.get(id))
      .filter(Boolean);
    return `<section class="hero"><div><p class="eyebrow">AN ATLAS OF ALGEBRAIC TOPOLOGY</p><h1>让定义相连，<br>让<em>证明可查</em>。</h1><p class="hero-desc">从链复形到 Poincaré 对偶，沿着数学的内在联系阅读。六卷知识、自然语言证明与 Lean 代码，在同一部图志中相互参照。</p><div class="hero-actions"><a class="button primary" href="#/library">${icon("book")}浏览知识库</a><a class="button" href="#/lean">${icon("code")}查看 Lean 定理库</a></div></div>${heroArt()}</section><div class="stat-strip">${[
      [D.stats.entries, "数学知识条目"],
      [D.stats.completeProofs, "完整文字证明"],
      [D.stats.figures, "原创数学配图"],
      [D.stats.leanVerified, "已核验 Lean 声明"],
    ]
      .map(
        ([v, l]) =>
          `<div class="stat-item"><span class="stat-value">${v}</span><span class="stat-label">${l}</span></div>`,
      )
      .join(
        "",
      )}</div><section><div class="section-head"><h2>循着六卷，建立知识体系</h2><p>从基础语言到流形的整体结构</p></div><div class="volumes-grid">${D.modules.map(volumeCard).join("")}</div></section><section><div class="section-head"><h2>选择一条研读路线</h2><a href="#/paths">全部路线</a></div><div class="pathway-grid">${D.pathways
      .slice(0, 3)
      .map(
        (p) =>
          `<div class="path-card"><p class="eyebrow">${e(p.level)} · ${p.entries.length} 个步骤</p><h3>${e(p.title)}</h3><p>${e(p.description)}</p><a href="#/paths/${p.id}">开始这条路线</a></div>`,
      )
      .join(
        "",
      )}</div></section><section><div class="section-head"><h2>从一个关键证明读起</h2><a href="#/library?kind=theorem">定理目录</a></div><div class="featured-list">${featured.map((x) => `<a class="featured-item" href="#/entry/${x.id}"><span class="featured-id">${x.id}</span><div><h3>${e(x.title)}</h3><p>${e(byModule.get(x.module).title)} · ${proofNames[x.proofLevel]}</p></div></a>`).join("")}</div></section><div class="section-note">${icon("shield")}<p><strong>每一项形式化成果都有明确范围。</strong> 自然语言中的一般定理与 Lean 中的具体声明分别标注。你可以查看源码、对应关系、公理依赖和构建记录，沿着证据继续阅读。</p></div>`;
  }
  function library(moduleId) {
    const m = byModule.get(moduleId);
    if (m) state.library.module = moduleId;
    const f = state.library;
    return `<header class="page-heading"><div><p class="eyebrow">${m ? "VOLUME " + m.number + " / " + e(m.titleEn) : "KNOWLEDGE LIBRARY"}</p><h1>${m ? e(m.title) : "数学知识目录"}</h1><p>${m ? e(m.description) : "定义、定理、例子与专题文章。每个条目都标明前置知识、证明层级和参考来源。"}</p></div><div class="heading-actions">${m ? `<a class="button small" href="volumes/${m.id}.html" target="_blank">${icon("print")}本卷阅读版</a>` : ""}<a class="button small" href="#/graph${m ? "?module=" + m.id : ""}">${icon("graph")}知识图谱</a></div></header>${m ? `<div class="module-intro" style="--module-color:${m.color}"><h3>读完这一卷，你将能够</h3><ul>${m.objectives.map((o) => `<li>${e(o)}</li>`).join("")}</ul></div>` : ""}<div class="filter-box"><div class="filter-row"><label class="field-search">${icon("search")}<input id="library-search" type="search" value="${e(f.q)}" placeholder="搜索中文、英文名称、知识编号或正文" aria-label="搜索知识条目"></label>${!m ? `<select id="library-module" aria-label="筛选理论模块"><option value="all">全部六卷</option>${D.modules.map((v) => `<option value="${v.id}" ${f.module === v.id ? "selected" : ""}>${e(v.title)}</option>`).join("")}</select>` : ""}<select id="library-proof" aria-label="筛选证明层级"><option value="all">全部证明层级</option>${Object.entries(
      proofNames,
    )
      .map(
        ([id, t]) =>
          `<option value="${id}" ${f.proof === id ? "selected" : ""}>${t}</option>`,
      )
      .join(
        "",
      )}</select><select id="library-formal" aria-label="筛选形式化关联"><option value="all">全部形式化状态</option><option value="mapped" ${f.formal === "mapped" ? "selected" : ""}>有关联核验声明</option><option value="unmapped" ${f.formal === "unmapped" ? "selected" : ""}>尚无核验对应</option></select></div><div class="filter-row" role="group" aria-label="条目类型">${[["all", "全部条目"], ...Object.entries(kinds)].map(([id, t]) => `<button class="filter-chip ${f.kind === id ? "active" : ""}" data-action="filter-kind" data-value="${id}" aria-pressed="${f.kind === id}">${t}</button>`).join("")}<button class="button ghost small" data-action="reset-filters" style="margin-left:auto">重置筛选</button></div></div><div id="library-results">${libraryResults()}</div>`;
  }
  function libraryResults() {
    const f = state.library;
    const matches = search(f.q).filter(
      (x) =>
        (f.module === "all" || x.module === f.module) &&
        (f.kind === "all" || x.kind === f.kind) &&
        (f.proof === "all" || x.proofLevel === f.proof) &&
        (f.formal === "all" ||
          (f.formal === "mapped"
            ? verifiedMappings(x).length > 0
            : verifiedMappings(x).length === 0)),
    );
    return `<div class="result-bar"><span>共 ${matches.length} 篇条目${f.q ? " · 全文搜索" : ""}</span><span>按${f.q ? "相关度" : "知识顺序"}排列</span></div>${matches.length ? `<div class="entry-list">${matches.map(entryRow).join("")}</div>` : `<div class="empty-state">${icon("search")}<h2>没有符合条件的条目</h2><p>试试更短的关键词，或清除模块和证明层级筛选。</p><button class="button" data-action="reset-filters">清除筛选</button></div>`}`;
  }
  function article(id) {
    const x = byId.get(id);
    if (!x) return notFound(id);
    const m = byModule.get(x.module),
      marked = notebook.bookmarks.includes(id),
      read = notebook.read.includes(id);
    notebook.recent = [id, ...notebook.recent.filter((t) => t !== id)].slice(
      0,
      30,
    );
    saveNotebook();
    const group = D.entries.filter((a) => a.module === x.module),
      i = group.findIndex((a) => a.id === id),
      prev = group[i - 1],
      next = group[i + 1];
    return `<div class="reader-layout"><div class="reader-column"><header class="reader-header"><div class="reader-meta"><a href="#/volume/${m.id}">第 ${m.number} 卷 · ${e(m.title)}</a><span>/</span><span class="mono">${id}</span>${badgeProof(x)}<span title="按正文长度估计的阅读时间；推导与练习需额外时间">约 ${x.readMinutes} 分钟</span></div><h1>${e(x.title)}</h1><div class="reader-subtitle">${e(x.titleEn)}</div><p class="reader-summary">${e(x.summary)}</p><div class="reader-actions"><button class="button ${marked ? "active" : ""}" data-action="bookmark" data-id="${id}" aria-pressed="${marked}">${icon("bookmark")}${marked ? "已收藏" : "收藏条目"}</button><button class="button ${read ? "active" : ""}" data-action="mark-read" data-id="${id}" aria-pressed="${read}">${icon("check")}${read ? "已读完" : "标记读完"}</button><button class="button" data-action="print">${icon("print")}打印</button><a class="button" href="sources/${id}.md" download="${id}.md">${icon("download")}原始文档</a><button class="button" data-action="font-smaller" aria-label="缩小阅读字号">A−</button><button class="button" data-action="font-larger" aria-label="放大阅读字号">A＋</button></div></header><div class="reader-tabs" role="tablist" aria-label="条目视图">${[
      ["text", "数学正文"],
      ["formal", "Lean 对应"],
      ["relations", "知识联系"],
      ["notes", "我的笔记"],
    ]
      .map(
        ([v, t]) =>
          `<button class="reader-tab ${state.tab === v ? "active" : ""}" role="tab" id="reader-tab-${v}" tabindex="${state.tab === v ? 0 : -1}" aria-controls="article-tab-content" aria-selected="${state.tab === v}" data-action="article-tab" data-value="${v}" data-id="${id}">${t}${v === "formal" && x.formalMappings.length ? ` (${x.formalMappings.length})` : ""}</button>`,
      )
      .join(
        "",
      )}</div><div id="article-tab-content" role="tabpanel" aria-labelledby="reader-tab-${state.tab}">${articleTab(x)}</div><div class="reader-bottom"><div class="tags">${(x.tags || []).map((t) => `<a class="tag" href="#/library?q=${encodeURIComponent(t)}">${e(t)}</a>`).join("")}</div><div class="next-prev">${prev ? `<a href="#/entry/${prev.id}"><small>本卷上一篇</small><strong>${e(prev.title)}</strong></a>` : "<div></div>"}${next ? `<a href="#/entry/${next.id}"><small>本卷下一篇</small><strong>${e(next.title)}</strong></a>` : ""}</div></div></div><aside class="reader-aside"><h3>本文目录</h3><nav class="toc" aria-label="本文目录">${x.toc
      .filter((t) => t.level <= 3)
      .map(
        (t) =>
          `<a class="depth${t.level}" href="#/entry/${id}?section=${t.id}" data-action="toc" data-target="${t.id}">${e(t.title)}</a>`,
      )
      .join(
        "",
      )}</nav><div class="aside-section"><h3>前置知识</h3>${x.prerequisites.length ? x.prerequisites.map((p) => `<a class="aside-prereq" href="#/entry/${p}"><div class="aside-label">${p}</div>${e(byId.get(p)?.title || p)}</a>`).join("") : '<p class="muted">本卷入口条目</p>'}</div><div class="aside-section"><h3>机器证明范围</h3><p class="muted">${verifiedMappings(x).length ? `本条目关联 ${verifiedMappings(x).length} 条已核验声明。精确覆盖范围见 Lean 对应。` : "本条目的数学正文不等同于已完成 Lean 形式化。"}</p><a class="button ghost small" href="#/graph?focus=${id}">查看局部知识图</a></div><div class="aside-section"><h3>参考来源</h3>${x.sources.map((s) => `<a class="aside-prereq" href="${e(s.url)}" target="_blank" rel="noopener noreferrer">${e(s.label || s.id)}<br><small>${e(s.locator || "")}</small></a>`).join("")}</div></aside></div>`;
  }
  function articleTab(x) {
    if (state.tab === "text") {
      const sections = x.proofLevel === "complete" && x.toc.filter(h => h.level === 2).length > 1;
      const bySection = sections && state.route.query.get("reading") === "steps";
      const control = sections ? `<div class="reading-mode"><button class="button small" data-action="section-reading" aria-pressed="${bySection}" aria-controls="article-prose">${bySection ? "展开全文" : "逐节研读"}</button></div>` : "";
      return `${control}<article class="prose" id="article-prose" aria-label="数学正文" data-by-section="${bySection}">${x.html}</article>`;
    }
    if (state.tab === "notes")
      return `<div class="callout"><h3>保留你的推导与问题</h3><p>笔记保存在此浏览器中，可从“我的阅读”导出备份。不会发送到服务器。</p></div><label for="entry-note" class="scope-label">${e(x.title)} · 阅读笔记</label><textarea class="note-area" id="entry-note" data-id="${x.id}" placeholder="记录尚未理解的证明步骤、自己的例子或待核对的条件…" maxlength="30000">${e(notebook.notes[x.id]?.text || "")}</textarea><div class="note-toolbar"><span id="note-status">自动保存</span><button class="button small" data-action="export-notebook">${icon("download")}导出全部笔记</button></div>`;
    if (state.tab === "relations") {
      const after = D.entries.filter((t) => t.prerequisites.includes(x.id));
      return `<div class="callout"><h3>教学先修关系</h3><p>下列关系来自数学内容编排；Lean 证明项的真实依赖在代码库中另行显示。</p></div><h2 style="font-size:19px">读这篇之前</h2>${
        x.prerequisites.length
          ? `<div class="entry-list">${x.prerequisites
              .map((p) => byId.get(p))
              .filter(Boolean)
              .map(entryRow)
              .join("")}</div>`
          : '<p class="muted">这是本路线的基础入口。</p>'
      }<h2 style="font-size:19px;margin-top:30px">这篇之后可以读</h2>${after.length ? `<div class="entry-list">${after.map(entryRow).join("")}</div>` : '<p class="muted">可继续阅读本卷下一篇或同一专题。</p>'}<div class="hero-actions"><a class="button" href="#/graph?focus=${x.id}">${icon("graph")}展开局部图谱</a></div>`;
    }
    const maps = x.formalMappings || [],
      core = maps.filter((m) => m.role === "core"),
      shown = state.articleFormalView === "core" && core.length ? core : maps;
    const guides = (D.lean.trails || []).filter((t) =>
      (t.knowledge_ids || []).includes(x.id),
    );
    return `<div class="callout ${maps.length ? "" : "gold"}"><h3>${maps.length ? "数学正文与 Lean 声明的对应范围" : "尚未建立本条目的核验对应"}</h3><p>${maps.length ? "每条声明都单独列明假设、来源及覆盖范围。特殊情形或代数模型不代表一般拓扑定理已经形式化。" : "你仍可完整阅读数学正文。当前版本不会把尚未运行验证的代码标记为已证明。"}</p></div>${guides.length ? `<div class="related-proof-guides"><h3>沿着完整证明主线读代码</h3>${guides.map((t) => `<a href="#/formal/${e(t.id)}">${icon("route")}${e(t.title)} →</a>`).join("")}</div>` : ""}${core.length ? `<div class="filter-row formal-scope-filter" role="group" aria-label="关联声明范围"><button class="filter-chip ${state.articleFormalView === "core" ? "active" : ""}" data-action="formal-view" data-value="core" data-id="${x.id}" aria-pressed="${state.articleFormalView === "core"}">核心结论 (${core.length})</button><button class="filter-chip ${state.articleFormalView === "all" ? "active" : ""}" data-action="formal-view" data-value="all" data-id="${x.id}" aria-pressed="${state.articleFormalView === "all"}">全部关联 (${maps.length})</button><span class="scope-label">辅助定义与引理保留在全部关联中</span></div>` : ""}${shown.map((m) => `<section class="formal-card"><header><h3>${e(m.declaration)}</h3><span class="badge ${m.status === "verified" ? "green" : "gold"}">${m.status === "verified" ? "已核验" : "待核验"}</span></header><div class="formal-body"><p><strong>对应层级：</strong>${e(coverageNames[m.coverage] || m.coverage || "待审查")}</p>${m.summary ? `<p>${e(m.summary.replace(/\*\*/g, ""))}</p>` : ""}<p class="muted">来源：${e(originNames[m.origin] || m.origin || "见源码记录")}</p></div><footer><span class="mono">${e(m.source || "")}</span><a href="#/lean?declaration=${encodeURIComponent(m.declaration)}">阅读代码与证据</a></footer></section>`).join("")}<a class="button" href="#/lean">${icon("code")}浏览完整 Lean 库</a>`;
  }
  function pathsPage(id) {
    const p = D.pathways.find((x) => x.id === id);
    if (p) {
      const steps = p.entries.map((x) => byId.get(x)).filter(Boolean),
        done = steps.filter((x) => notebook.read.includes(x.id)).length;
      return `<div class="route-detail"><header class="page-heading"><div><p class="eyebrow">READING PATH / ${e(p.level)}</p><h1>${e(p.title)}</h1><p>${e(p.description)}</p></div></header><div class="section-note">${icon("route")}<div><p>${e(p.subtitle)}</p><p>已读完 ${done} / ${steps.length} 篇 · 预计精读 ${steps.reduce((s, x) => s + x.readMinutes, 0)} 分钟，习题与推导需要额外时间。</p></div></div><div class="progress-track"><span style="width:${(done / steps.length) * 100}%"></span></div>${steps.map((x, i) => `<div class="pathway-step ${notebook.read.includes(x.id) ? "read" : ""}"><div class="step-no">${String(i + 1).padStart(2, "0")}</div><div><h3><a href="#/entry/${x.id}">${e(x.title)}</a></h3><p>${e(x.summary)}</p></div><a class="button small" href="#/entry/${x.id}">${notebook.read.includes(x.id) ? "重读" : "阅读"}</a></div>`).join("")}</div>`;
    }
    return `<header class="page-heading"><div><p class="eyebrow">GUIDED READING</p><h1>沿着问题，组织阅读</h1><p>先修关系确定阅读顺序。你可以按六卷目录系统学习，也可以围绕一个目标定理走完一条证明路线。</p></div></header><div class="pathway-grid">${D.pathways.map((p) => `<div class="path-card"><p class="eyebrow">${e(p.level)} · ${p.entries.length} 篇</p><h3>${e(p.title)}</h3><p>${e(p.description)}</p><a href="#/paths/${p.id}">阅读路线与步骤</a></div>`).join("")}</div><div class="section-note">${icon("info")}<p>建议第一次接触同调的读者从“从边界到同调”开始。读过基础课程后，可沿杯积、示性类和对偶路线继续。每篇文献的学习状态由你手动标记。</p></div>`;
  }
  function referencesPage() {
    return `<header class="page-heading"><div><p class="eyebrow">BIBLIOGRAPHY</p><h1>回到数学的来源</h1><p>知识条目使用独立编写的中文讲解，并指向经典原著和官方形式化文档。引用位置见每篇条目的参考文献。</p></div></header><div class="reference-grid">${D.references.map((r) => `<article class="reference-card"><span class="reference-id">${e(r.id)}</span><h2>${e(r.title)}</h2><div class="author">${e(r.authors)}${r.year ? " · " + r.year : ""}</div><p>${e(r.description)}</p><div class="tags">${(r.topics || []).map((t) => `<span class="tag">${e(t)}</span>`).join("")}</div><a class="button small" href="${e(r.url)}" target="_blank" rel="noopener noreferrer">${icon("external")}${e(r.access || "作者 / 官方页面")}</a></article>`).join("")}</div><div class="section-note">${icon("book")}<p>本项目不附带商业教材扫描件。数学示意图由项目制作；第三方软件的许可证与版本清单随源码一并提供。外部文献链接需要网络，正文和图形可离线阅读。</p></div>`;
  }
  const leanKindNames = {
    theorem: "定理",
    definition: "定义",
    structure: "结构",
    inductive: "归纳类型",
  };
  function filteredLean() {
    return (D.lean.catalog || []).filter(
      (d) =>
        (state.lean.module === "all" || d.module === state.lean.module) &&
        (state.lean.kind === "all" || d.kind === state.lean.kind) &&
        (!state.lean.q ||
          normalize(
            `${d.declaration || d.name} ${d.description || ""} ${d.summary || ""} ${d.statement || ""} ${(d.knowledge_ids || []).join(" ")} ${(d.knowledge_ids || []).map((id) => byId.get(id)?.title || "").join(" ")}`,
          ).includes(normalize(state.lean.q))),
    );
  }
  function leanPage() {
    const cat = D.lean.catalog || [],
      filtered = filteredLean();
    if (!state.lean.selected && filtered[0])
      state.lean.selected = filtered[0].declaration || filtered[0].name;
    const selected =
      cat.find((d) => (d.declaration || d.name) === state.lean.selected) ||
      filtered[0];
    const trails = D.lean.trails || [];
    const kindCounts = new Map();
    for (const {kind} of cat) kindCounts.set(kind, (kindCounts.get(kind) || 0) + 1);
    const kindSummary = Object.entries(leanKindNames)
      .filter(([kind]) => kindCounts.has(kind))
      .map(([kind, label]) => `${kindCounts.get(kind)} 个${label}`).join(" · ");
    return `<header class="page-heading"><div><p class="eyebrow">FORMAL MATHEMATICS</p><h1>Lean 形式化定理库</h1><p>沿着数学论证阅读代码，核对每条声明的假设、公理和实际证明范围。复用的 mathlib 结果与项目证明分别记录。</p></div><div class="heading-actions"><a class="button small" href="#/graph?mode=proof">${icon("graph")}机器依赖</a><a class="button small" href="#/quality">${icon("shield")}核验记录</a></div></header>${trails.length ? `<section class="formal-trails"><div class="section-head"><h2>从一条完整论证读起</h2><p>${trails.length} 条核心形式化路径</p></div><div class="formal-trail-grid">${trails.map((t) => `<a class="formal-trail-card" href="#/formal/${e(t.id)}"><span class="eyebrow">${e(t.id.toUpperCase())}</span><h3>${e(t.title)}</h3><p>${e(t.summary || t.scope || "数学正文、关键步骤与实际核验声明。")}</p><span>阅读证明路径 →</span></a>`).join("")}</div></section>` : ""}<div class="filter-box"><div class="filter-row"><label class="field-search">${icon("search")}<input id="lean-search" type="search" placeholder="搜索声明、中文知识名称或知识编号" value="${e(state.lean.q)}" aria-label="搜索 Lean 声明"></label><select id="lean-module" aria-label="筛选 Lean 理论模块"><option value="all">全部模块</option>${D.modules.map((m) => `<option value="${m.id}" ${state.lean.module === m.id ? "selected" : ""}>${e(m.title)}</option>`).join("")}</select><select id="lean-kind" aria-label="筛选 Lean 声明类型"><option value="all">所有声明类型</option>${Object.entries(
      leanKindNames,
    )
      .map(
        ([id, name]) =>
          `<option value="${id}" ${state.lean.kind === id ? "selected" : ""}>${name}</option>`,
      )
      .join(
        "",
      )}</select></div><div class="result-bar"><span id="lean-match-count">${filtered.length} 条匹配声明</span><span>${kindSummary}</span></div></div>${cat.length ? `<div class="lean-layout"><div class="lean-list" id="lean-list" aria-label="Lean 声明列表">${leanList(filtered)}</div><section class="lean-details" id="lean-details">${selected ? leanDetail(selected) : '<p class="muted">没有符合条件的声明。</p>'}</section></div>` : `<div class="empty-state">${icon("code")}<h2>当前构建尚未载入 Lean 证明报告</h2><p>网站内容构建与 Lean 核验分开进行；验证报告生成后会随版本加入。</p></div>`}<div class="section-head"><h2>源文件</h2><p>${D.lean.files.length} 个 Lean 文件</p></div><div class="source-list">${D.lean.files.map((f) => `<a href="#/source?file=${encodeURIComponent(f.path)}">${e(f.path)}</a>`).join("")}</div>`;
  }
  function updateLean() {
    const list = filteredLean();
    if (!list.some((d) => d.declaration === state.lean.selected))
      state.lean.selected = list[0]?.declaration || null;
    $("#lean-list").innerHTML = leanList(list);
    $("#lean-match-count").textContent = `${list.length} 条匹配声明`;
    $("#lean-details").innerHTML = list.length
      ? leanDetail(
          list.find((d) => d.declaration === state.lean.selected) || list[0],
        )
      : '<div class="empty-state"><h2>没有符合条件的声明</h2><p>试试知识名称、编号或更短的英文名称。</p></div>';
  }
  function leanList(list) {
    return (
      list
        .map((d) => {
          const n = d.declaration || d.name;
          return `<button data-action="lean-select" data-name="${e(n)}" class="${n === state.lean.selected ? "active" : ""}" aria-pressed="${n === state.lean.selected}">${e(n.replace(/^TopoAtlas\./, ""))}<small>${e(leanKindNames[d.kind] || d.kind)} · ${e(originNames[d.origin] || d.origin || "项目声明")} · ${e(coverageNames[d.coverage] || d.coverage || "范围见说明")}</small></button>`;
        })
        .join("") || '<div class="empty-state"><p>没有找到声明</p></div>'
    );
  }
  function sourceFor(d) {
    const p = String(d.source || d.file || "").replace(/^lean\//, "");
    return (
      D.lean.files.find((f) => f.path === p) ||
      D.lean.files.find((f) => p.endsWith(f.path))
    );
  }
  function codeHTML(code, highlight = "", start = 1) {
    return code
      .split("\n")
      .map(
        (line, i) =>
          `<span class="code-line ${highlight && line.includes(highlight) ? "highlight" : ""}" data-line="${i + start}">${e(line) || " "}</span>`,
      )
      .join("");
  }
  function excerptFor(d, file) {
    const lines = file.content.split("\n"),
      start = Math.max(0, (d.line || 1) - 1),
      following = D.lean.catalog
        .filter((n) => n.source === d.source && n.line > d.line)
        .map((n) => n.line - 1)
        .sort((a, b) => a - b);
    let end = Math.min(following[0] || lines.length, start + 100);
    while (
      end > start &&
      (!lines[end - 1].trim() ||
        /^(@\[|end(?: |$)|namespace |variable )/.test(lines[end - 1]))
    )
      end--;
    if (end > start && lines[end - 1].trim().endsWith("-/")) {
      let j = end - 1;
      while (j > start && !lines[j].includes("/--")) j--;
      if (j > start) end = j;
    }
    while (end > start && !lines[end - 1].trim()) end--;
    return {
      code: lines.slice(start, end).join("\n"),
      start: start + 1,
      end,
      partial: end < lines.length,
    };
  }
  function leanDetail(d) {
    const name = d.declaration || d.name,
      file = sourceFor(d),
      axioms = d.axioms || [],
      ids = d.knowledge_ids || d.knowledgeIds || [],
      excerpt = file ? excerptFor(d, file) : null;
    const description = (
      d.description ||
      d.summary ||
      "精确类型与假设见 Lean 源代码及审计记录。"
    ).replace(/\*\*/g, "");
    return `<p class="eyebrow">${e(leanKindNames[d.kind] || "DECLARATION")} / ${e(byModule.get(d.module)?.title || "基础支持")}</p><h2 class="mono">${e(name)}</h2><div class="lean-detail-meta"><span class="badge ${d.status === "verified" ? "green" : "gold"}">${d.status === "verified" ? "已通过核验" : "尚未核验"}</span><span class="badge">${e(coverageNames[d.coverage] || d.coverage || "范围见说明")}</span><span class="badge">${e(originNames[d.origin] || d.origin || "来源见记录")}</span></div><div class="callout"><h3>数学说明与适用范围</h3><p>${e(description)}</p>${d.scope ? `<p>${e(d.scope)}</p>` : ""}${d.limitations ? `<p>${e(Array.isArray(d.limitations) ? d.limitations.join("；") : d.limitations)}</p>` : ""}</div>${d.statement ? `<details class="type-details"><summary>查看 Lean 输出的类型与参数</summary><pre><code>${e(d.statement)}</code></pre><p class="scope-label">类型中的 ⋯ 是 Lean 打印时省略的已验证证明参数；实际证明体与依赖请在源码和审计记录中核对。</p></details>` : ""}<dl class="facts-grid"><dt>源文件</dt><dd class="mono">${file ? `<a href="#/source?file=${encodeURIComponent(file.path)}">${e(file.path)}</a>` : e(d.source || d.file || "见构建记录")}</dd><dt>公理依赖</dt><dd class="mono">${axioms.length ? axioms.map(e).join(", ") : d.status === "verified" ? "无公理依赖（以审计输出为准）" : "待生成审计"}</dd><dt>关联知识</dt><dd>${ids.map((id) => `<a href="#/entry/${id}" style="color:var(--accent)">${e(byId.get(id)?.title || id)}</a>`).join("、") || "基础支持声明"}</dd></dl><div class="hero-actions" style="margin:16px 0"><a class="button small" href="#/graph?mode=proof&focus=${encodeURIComponent(name)}">${icon("graph")}这条声明的真实依赖</a></div>${window.TopoAtlasAcceptance.dependencyClosure(D, name)}${file ? `<div class="code-toolbar"><span>源码节选 · 第 ${excerpt.start}–${excerpt.end} 行</span><div><button class="button small" data-action="copy-source" data-file="${e(file.path)}">${icon("copy")}复制整份源码</button> <button class="button small" data-action="download-source" data-file="${e(file.path)}">${icon("download")}下载</button></div></div><pre class="code-view" style="max-height:560px"><code>${codeHTML(excerpt.code, name.split(".").at(-1), excerpt.start)}</code></pre><p class="scope-label">节选保留真实行号；命名空间、变量与导入请在<a href="#/source?file=${encodeURIComponent(file.path)}">完整源文件</a>中阅读。复现命令见项目 README。</p>` : '<p class="muted">此声明的源码位置详见关联的 mathlib 固定版本。</p>'}`;
  }
  function sourcePage(file) {
    const f = D.lean.files.find((x) => x.path === file);
    return f
      ? `<header class="page-heading"><div><p class="eyebrow">LEAN SOURCE</p><h1>源码阅读</h1><p class="mono">${e(f.path)}</p></div><a class="button small" href="#/lean">返回声明目录</a></header><div class="code-toolbar"><span>${e(f.path)}</span><div><button class="button small" data-action="copy-source" data-file="${e(f.path)}">${icon("copy")}复制源代码</button> <button class="button small" data-action="download-source" data-file="${e(f.path)}">${icon("download")}下载源码</button></div></div><pre class="code-view"><code>${codeHTML(f.content)}</code></pre>`
      : notFound(file);
  }
  function formalTrailPage(id) {
    const trail = (D.lean.trails || []).find((t) => t.id === id);
    if (!trail) return notFound(id);
    const declarations = new Map(D.lean.catalog.map((d) => [d.declaration, d]));
    return `<div class="reader-layout formal-reading"><div class="reader-column"><header class="reader-header"><p class="eyebrow">GUIDED FORMALIZATION / ${e(trail.id.toUpperCase())}</p><h1>${e(trail.title)}</h1><p class="reader-subtitle">${e(trail.subtitle || "")}</p><span class="badge green">${e(trail.scope_label)}</span><p class="reader-summary">${e(trail.scope)}</p><div class="formal-goal">${e(trail.goal)}</div><div class="hero-actions"><a class="button" href="#/entry/${trail.knowledge_ids?.at(-1) || ""}">${icon("book")}数学知识条目</a><a class="button" href="#/graph?mode=proof&focus=${encodeURIComponent(trail.core_declaration)}">${icon("graph")}核心结论的机器依赖</a></div></header><div class="proof-sequence">${trail.steps
      .map(
        (step, i) =>
          `<section class="proof-step" id="proof-step-${i}" tabindex="-1"><div class="proof-step-marker">${String(i + 1).padStart(2, "0")}</div><div class="proof-step-body"><h2>${e(step.title)}</h2><p>${e(step.explanation)}</p>${step.declarations
            .map((name) => {
              const d = declarations.get(name),
                file = d ? sourceFor(d) : null,
                excerpt = file ? excerptFor(d, file) : null;
              return `<details class="step-code"><summary><span class="mono">${e(name.replace(/^TopoAtlas\./, ""))}</span><span class="badge ${d?.status === "verified" ? "green" : "gold"}">${d?.status === "verified" ? "已核验" : "查看目录"}</span></summary>${d ? `<p class="scope-label">${e((d.description || "").replace(/\*\*/g, ""))} <a href="#/lean?declaration=${encodeURIComponent(name)}">类型与公理记录 →</a></p>` : ""}${excerpt ? `<pre class="code-view"><code>${codeHTML(excerpt.code, name.split(".").at(-1), excerpt.start)}</code></pre>` : ""}</details>`;
            })
            .join("")}</div></section>`,
      )
      .join(
        "",
      )}</div><div class="callout gold"><h3>这条证明路径尚未覆盖的部分</h3><ul>${(trail.gaps || []).map((g) => `<li>${e(g)}</li>`).join("")}</ul></div><div class="next-prev"><a href="#/lean"><span>返回</span><strong>Lean 形式化定理库</strong></a><a href="#/lean?declaration=${encodeURIComponent(trail.core_declaration)}"><span>继续核对</span><strong>核心定理的源码与公理</strong></a></div></div><aside class="reader-aside"><div class="aside-section"><h3>证明步骤</h3><nav class="toc">${trail.steps.map((step, i) => `<a href="#/formal/${e(id)}" data-action="jump" data-target="proof-step-${i}">${i + 1}. ${e(step.title)}</a>`).join("")}</nav></div><div class="aside-section"><h3>配套数学正文</h3>${(trail.knowledge_ids || []).map((k) => `<a class="aside-link" href="#/entry/${k}">${e(byId.get(k)?.title || k)}</a>`).join("")}</div><div class="aside-section"><h3>阅读方法</h3><p>先读每一步中文说明，再展开对应 Lean 声明。源码节选中使用的变量、类型与导入可在完整文件中核对。</p></div></aside></div>`;
  }
  function graphPage() {
    const mode = state.graphMode;
    return `<header class="page-heading graph-heading"><div><h1>知识图谱</h1>
      <p>沿先修关系探索六卷代数拓扑，或切换到 Lean 查看证明依赖。</p></div>
      <button class="button small" data-action="export-graph">${icon("download")}导出完整 JSON</button></header>
    <section id="graph-workspace" class="graph-workspace" data-mode="${mode}" aria-label="交互图谱">
      <div class="graph-toolbar">
        <div class="graph-mode" role="group" aria-label="图谱类型">
          <button data-action="graph-mode" data-value="concept" class="${mode === "concept" ? "active" : ""}" aria-pressed="${mode === "concept"}">数学知识星图</button>
          <button data-action="graph-mode" data-value="proof" class="${mode === "proof" ? "active" : ""}" aria-pressed="${mode === "proof"}">Lean 机器依赖</button>
        </div>
        <select id="graph-module" aria-label="图谱理论筛选"><option value="all">全部六卷</option>
          ${D.modules.map(m => `<option value="${e(m.id)}" ${state.graphModule === m.id ? "selected" : ""}>${e(m.title)}</option>`).join("")}</select>
        <button class="button small" data-action="graph-clear">查看全图</button>
        <div class="proof-camera">
          <button class="icon-button" data-action="graph-in" aria-label="放大图谱">${icon("plus")}</button>
          <button class="icon-button" data-action="graph-out" aria-label="缩小图谱">${icon("minus")}</button>
          <button class="icon-button" data-action="graph-fit" aria-label="适合画布">${icon("fit")}</button>
        </div>
      </div>
      <div class="graph-options">
        <label>定位节点 <select id="graph-focus-select" aria-label="选择图谱节点"></select></label>
        <label>展开范围 <select id="graph-hops" aria-label="展开相邻层数">
          <option value="1" ${state.graphHops === 1 ? "selected" : ""}>一层相邻</option>
          <option value="2" ${state.graphHops === 2 ? "selected" : ""}>两层相邻</option></select></label>
        <label id="graph-kind-label"><span id="graph-kind-name">关系类型</span> <select id="graph-edge-kind" aria-label="筛选机器引用类型"><option value="all">类型与证明</option><option value="proof">证明项引用</option><option value="type">声明类型引用</option></select></label>
        <label id="graph-external-label" class="checkbox-label"><input id="graph-external" type="checkbox" ${state.graphExternal ? "checked" : ""}> 包含基础库</label>
      </div>
      <div class="graph-body"><div id="graph-canvas" role="region" aria-label="数学知识关系图"></div><aside class="graph-detail" id="graph-detail" aria-label="图谱详情"></aside></div>
    </section>
    <div class="graph-legend">${D.modules.map(m => `<span><i class="legend-swatch" style="background:${m.color}"></i>${e(m.title)}</span>`).join("")}</div>
    <p class="graph-hint" id="graph-summary" role="status"></p>
    <details class="graph-accessible"><summary>以文字浏览当前关系（键盘可用）</summary><ul id="graph-edge-list"></ul></details>`;
  }
  function torusCanvas() {
    return `<div class="torus-scene" tabindex="0" role="group" aria-label="三维环面。方向键旋转，加减键缩放，空格切换动态，Home 复位。也可使用上方定位节点。"><canvas class="torus-gpu" aria-hidden="true"></canvas><canvas class="torus-overlay" aria-hidden="true"></canvas><div class="torus-stars"></div></div>
      <div class="torus-caption"><strong>环面星图</strong><span aria-label="环面是两个圆的乘积">T² = S¹ × S¹</span></div>
      <div class="torus-gestures"><span class="mouse-gesture">拖动旋转 · 滚轮缩放</span><span class="touch-gesture">单指旋转 · 双指缩放</span></div>
      <div class="torus-dock" role="group" aria-label="星图视角控制">
        <button class="motion-button" data-action="graph-motion" title="播放或暂停星图动态" aria-label="播放星图动态" aria-pressed="false"><span class="motion-icon"></span><span class="motion-text">动态</span></button>
        <button data-action="graph-out" aria-label="缩小星图" title="缩小">${icon("minus")}</button><output id="torus-zoom" aria-label="缩放比例" aria-live="off">100%</output>
        <button data-action="graph-in" aria-label="放大星图" title="放大">${icon("plus")}</button>
        <button class="dock-separator" data-action="graph-fit" aria-label="复位星图视角" title="复位视角">${icon("reset")}</button>
        <button data-action="graph-expand" aria-label="全屏查看星图" aria-pressed="false" title="全屏查看星图">${icon("fit")}</button>
      </div>`;
  }
  function starDirectory(view) {
    const counts = new Map();
    for (const n of (["all","prerequisite"].includes(state.graphRelation) ? D.graph.nodes : view.nodes)) counts.set(n.module, (counts.get(n.module) || 0) + 1);
    return `<h3>六卷星区</h3><p class="star-stats">${view.nodes.length} 个星点 · ${view.edges.length} 条${state.graphRelation === "prerequisite" ? "先修关系" : "数学关系"}</p>
      <div class="star-volumes">${D.modules.map(m => `<button data-action="graph-volume" data-id="${e(m.id)}" aria-pressed="${state.graphModule === m.id}">
        <i style="--volume:${m.color}"></i><span>${e(m.title)}</span><small>${counts.get(m.id) || 0}</small></button>`).join("")}</div>
      <p>点选星点可停住视角、打开条目。光点沿当前关系的箭头前进。</p>`;
  }
  function showStar(id, center = false) {
    const x = byId.get(id);
    if (!x) return;
    state.graph?.select(id, center);
    const follows = D.entries.filter(t => t.prerequisites.includes(id));
    function connections(title, items, direction) {
      return `<section class="star-relations ${direction}"><h4>${title}<small>${items.length}</small></h4>${items.length ?
        items.map(n => `<div><button data-action="graph-trace" data-id="${e(n.id)}" title="在星图中定位">${e(n.title)}</button>
          <a href="#/entry/${e(n.id)}" aria-label="阅读${e(n.title)}" title="阅读条目">${icon("book")}</a></div>`).join("") :
        `<p>${direction === "prior" ? "可从这里开始阅读。" : "当前图谱的这条路径到此结束。"}</p>`}</section>`;
    }
    $("#graph-detail").innerHTML = `<p class="star-identity">${e(id)} · ${e(byModule.get(x.module)?.title)}</p>
      <h3>${e(x.title)}</h3><p>${e(x.summary)}</p>
      <a class="button primary" href="#/entry/${e(id)}">${icon("book")}阅读知识条目</a>
      <button class="button small" data-action="graph-focus" data-id="${e(id)}">只看附近关系</button>
      ${connections("先修知识", x.prerequisites.map(k => byId.get(k)).filter(Boolean), "prior")}
      ${connections("后续条目", follows, "next")}${semanticConnections(id)}`;
    $("#graph-detail").scrollTop = 0;
  }
  function updateExpandControl() {
    const workspace = $("#graph-workspace"), button = $('[data-action="graph-expand"]');
    if (!workspace || !button) return;
    const expanded = document.fullscreenElement === workspace || workspace.classList.contains("is-expanded");
    button.setAttribute("aria-pressed", String(expanded));
    button.title = expanded ? "退出全屏" : "全屏查看星图";
    button.setAttribute("aria-label", button.title);
  }
  document.addEventListener("fullscreenchange", updateExpandControl);
  function semanticConnections(id) {
    const rows = D.graph.edges.filter(r => r.type !== "prerequisite" && (r.target === id || r.source === id));
    if (!rows.length) return "";
    return '<section class="star-relations"><h4>数学联系</h4>' + rows.map(r => {
      const other = r.source === id ? r.target : r.source;
      return `<article><small>${e(relationNames[r.type])}</small><a href="#/entry/${e(other)}">${e(byId.get(other)?.title)}</a><p>${e(r.evidence)}</p></article>`;
    }).join("") + "</section>";
  }
  function normalizedProofGraph() {
    return Core.proofGraph(D.lean.graph || {});
  }
  function syncGraphRoute() {
    const q = new URLSearchParams();
    if (state.graphMode === "proof") {
      q.set("mode", "proof");
      if (!state.graphFocus) q.set("view", "all");
    }
    if (state.graphModule !== "all") q.set("module", state.graphModule);
    if (state.graphFocus) q.set("focus", state.graphFocus);
    if (state.graphExternal) q.set("external", "1");
    if (state.graphHops !== 1) q.set("hops", state.graphHops);
    if (state.graphMode === "proof" && state.graphEdgeKind !== "all") q.set("kind", state.graphEdgeKind);
    if (state.graphMode === "concept" && state.graphRelation !== "prerequisite") q.set("relation", state.graphRelation);
    history.replaceState(null, "", `#/graph${q.size ? "?" + q : ""}`);
  }
  function initGraph() {
    if (state.graph) {
      state.graph.destroy();
      state.graph = null;
    }
    const target = $("#graph-canvas");
    if (!target) return;
    target.replaceChildren();
    $("#graph-workspace").dataset.mode = state.graphMode;
    const proof = state.graphMode === "proof",
      raw = proof ? normalizedProofGraph() : D.graph;
    const view = Core.graphView(raw, {
      module: state.graphModule,
      focus: state.graphFocus,
      hops: state.graphHops,
      includeExternal: proof && state.graphExternal,
      edgeKind: proof ? state.graphEdgeKind : state.graphRelation,
      maxNodes: proof ? 160 : Infinity,
      onlyWithEdges: !proof && !["all","prerequisite"].includes(state.graphRelation),
    });
    const { nodes, edges, focus } = view;
    state.graphFocus = focus;
    $("#graph-kind-name").textContent = proof ? "引用来源" : "关系类型";
    const selector = $("#graph-edge-kind");
    const choicesByType = proof ? {all:"类型与证明",proof:"证明项引用",type:"声明类型引用"} : {all:"全部数学联系",...relationNames};
    selector.innerHTML = Object.entries(choicesByType).map(([k,v]) => '<option value="'+e(k)+'">'+e(v)+'</option>').join("");
    selector.setAttribute("aria-label", proof ? "筛选机器引用类型" : "筛选数学关系类型");
    $("#graph-external-label").hidden = !proof;
    $("#graph-edge-kind").value = proof ? state.graphEdgeKind : state.graphRelation;
    $("#graph-edge-kind").setAttribute("aria-label", proof ? "筛选机器引用类型" : "筛选数学关系类型");
    const choices = raw.nodes.filter(
      (n) =>
        (state.graphModule === "all" || n.module === state.graphModule) &&
        (!n.external || state.graphExternal),
    );
    $("#graph-focus-select").innerHTML =
      '<option value="">选择节点，展开附近关系…</option>' +
      choices
        .map(
          (n) =>
            `<option value="${e(n.id)}" ${n.id === focus ? "selected" : ""}>${e(proof ? n.id.replace(/^TopoAtlas\./, "") : n.id + " · " + n.title)}</option>`,
        )
        .join("");
    $("#graph-summary").textContent =
      `当前展示 ${nodes.length} 个节点、${edges.length} 条关系。${proof ? "箭头：被引用声明 → 引用者。类型和证明中的重复引用合并显示；原始 JSON 保留导出方向与两类边。" : (state.graphRelation === "prerequisite" ? "箭头从前置知识指向后续条目。" : "箭头由关系起点指向目标。每条关系的类型与依据见下方清单。")}${focus ? " 已限制为所选节点的 " + state.graphHops + " 层邻域。" : ""}${view.truncated ? " 当前范围节点较多，画布展示前 160 个；完整信息见 JSON。" : ""}`;
    const nodeLink = (id) =>
      proof
        ? D.lean.catalog.some((d) => d.declaration === id)
          ? `<a href="#/lean?declaration=${encodeURIComponent(id)}">${e(id)}</a>`
          : e(id)
        : `<a href="#/entry/${id}">${e(byId.get(id)?.title || id)}</a>`;
    $("#graph-edge-list").innerHTML =
      edges
        .map(
          (ed) =>
            `<li>${nodeLink(ed.source)} <span aria-label="指向">→</span> ${nodeLink(ed.target)}${proof ? ` <span class="muted">（${ed.kinds.map((k) => (k === "type" ? "类型" : "证明")).join("、")}）</span>` : " · " + (ed.evidenceItems || []).map(item => e(relationNames[item.kind] || item.kind) + " · " + e(item.text)).join(" / ")}</li>`,
        )
        .join("") || "<li>当前范围没有关系。</li>";
    $("#graph-detail").innerHTML = proof
      ? '<h3>从一个证明出发</h3><p>点选声明查看说明。箭头从被引用声明指向引用者。滚轮缩放，拖动空白处平移。</p>'
      : starDirectory(view);
    if (!nodes.length) {
      target.innerHTML =
        '<div class="empty-state" style="height:100%;border:0"><h2>当前范围没有节点</h2><p>请调整模块或依赖类型。</p></div>';
      return;
    }
    if (!proof) {
      target.innerHTML = torusCanvas();
      state.graph = new window.TopoAtlasTorus($(".torus-scene", target), {
        graph: D.graph, modules: D.modules, view, moduleId: state.graphModule, onSelect: showStar,
        motionPreference: storage.get("starMotion", null),
        onMotion: (playing, preference) => {
          const button = target.querySelector('[data-action="graph-motion"]');
          button.setAttribute("aria-pressed", String(playing));
          button.setAttribute("aria-label", playing ? "暂停星图动态" : "播放星图动态");
          button.title = playing ? "暂停自转与关系光流" : "播放自转与关系光流";
          button.querySelector(".motion-icon").innerHTML = icon(playing ? "pause" : "play");
          button.querySelector(".motion-text").textContent = playing ? "暂停" : "播放";
          if (preference != null) storage.set("starMotion", preference);
        },
        onZoom: value => { $("#torus-zoom").textContent = Math.round(value * 100) + "%"; },
      });
      if (focus) showStar(focus);
      updateExpandControl();
      syncGraphRoute();
      return;
    }
    if (typeof window.cytoscape !== "function") {
      target.innerHTML =
        '<div class="empty-state"><p>图形组件未载入。你仍可使用下面的文字关系列表。</p></div>';
      return;
    }
    const dark = document.documentElement.dataset.theme === "dark",
      counts = {},
      positions = {};
    if (focus) {
      const rings = {};
      for (const n of nodes) {
        const d = view.distance.get(n.id) || 0;
        (rings[d] ??= []).push(n);
      }
      for (const [d, ns] of Object.entries(rings)) {
        ns.forEach((n, i) => {
          const angle = (i / ns.length) * Math.PI * 2 - Math.PI / 2,
            r = Number(d) * (ns.length > 14 ? 300 : 210);
          positions[n.id] = { x: Math.cos(angle) * r, y: Math.sin(angle) * r };
        });
      }
    } else
      nodes.forEach((n) => {
        const mod = n.module || "external",
          mi = D.modules.findIndex((m) => m.id === mod),
          col = mi < 0 ? 3 : mi % 3,
          row = mi < 0 ? 0 : Math.floor(mi / 3);
        const j = counts[mod] || 0;
        counts[mod] = j + 1;
        positions[n.id] = {
          x: col * 480 + (j % 3) * 135,
          y: row * 640 + Math.floor(j / 3) * 95,
        };
      });
    const elements = [
      ...nodes.map((n) => ({
        data: {
          id: n.id,
          label: n.id.split(".").slice(-2).join("."),
          color:
            byModule.get(n.module)?.color ||
            (n.external ? "#8b9890" : "#477f6a"),
          external: !!n.external,
        },
        position: positions[n.id],
      })),
      ...edges.map((ed, i) => ({
        data: {
          id: `edge-${i}`,
          source: ed.source,
          target: ed.target,
          typeOnly: ed.kinds.length === 1 && ed.kinds[0] === "type",
        },
      })),
    ];
    state.graph = window.cytoscape({
      container: target,
      elements,
      layout: { name: "preset", fit: true, padding: 50 },
      style: [
        {
          selector: "node",
          style: {
            "background-color": "data(color)",
            width: 18,
            height: 18,
            label: "data(label)",
            "font-family": "Noto Sans CJK SC, Microsoft YaHei, sans-serif",
            "font-size": 12,
            color: dark ? "#cfdfd6" : "#344b42",
            "text-valign": "bottom",
            "text-margin-y": 8,
            "text-wrap": "wrap",
            "text-max-width": 125,
            "text-background-color": dark ? "#192724" : "#fff",
            "text-background-opacity": 0.9,
            "text-background-padding": 3,
            "text-background-shape": "roundrectangle",
          },
        },
        {
          selector: "edge",
          style: {
            width: 1.2,
            "line-color": dark ? "#577164" : "#b1c6b8",
            "target-arrow-color": dark ? "#75947f" : "#91ad9d",
            "target-arrow-shape": "triangle",
            "curve-style": "bezier",
            "arrow-scale": 0.65,
            opacity: 0.65,
          },
        },
        { selector: "edge[?typeOnly]", style: { "line-style": "dashed" } },
        {
          selector: "node[?external]",
          style: { shape: "diamond", width: 13, height: 13 },
        },
        { selector: ".faded", style: { opacity: 0.2 } },
        {
          selector: ".emphasis",
          style: {
            width: 25,
            height: 25,
            "border-width": 3,
            "border-color": dark ? "#d8e8d9" : "#aecbb6",
            "z-index": 10,
          },
        },
        {
          selector: ".active-edge",
          style: {
            "line-color": "#648c73",
            "target-arrow-color": "#648c73",
            width: 2,
            opacity: 1,
          },
        },
      ],
      minZoom: 0.12,
      maxZoom: 4,
      wheelSensitivity: 0.22,
    });
    state.graph.on("tap", "node", (event) =>
      selectProofNode(event.target.id()),
    );
    if (focus) selectProofNode(focus);
    syncGraphRoute();
  }
  function selectProofNode(id) {
    const cy = state.graph;
    if (!cy) return;
    const n = cy.getElementById(id);
    cy.elements().removeClass("faded emphasis active-edge");
    cy.elements().addClass("faded");
    const ne = n.closedNeighborhood();
    ne.removeClass("faded");
    n.addClass("emphasis");
    ne.edges().addClass("active-edge");
    const d = D.lean.catalog.find((x) => (x.declaration || x.name) === id);
    $("#graph-detail").innerHTML =
      `<p class="eyebrow">LEAN DECLARATION</p><h3 class="mono" style="font-size:13px;overflow-wrap:anywhere">${e(id)}</h3><p>${e((d?.description || d?.summary || "该节点是编译环境中实际引用的声明。").replace(/\*\*/g, ""))}</p><p>${n.connectedEdges().length} 条直接关联</p>${d ? `<a class="button" href="#/lean?declaration=${encodeURIComponent(id)}">阅读代码与核验</a><button class="button small" data-action="graph-focus" data-id="${e(id)}">只看附近关系</button>` : '<p class="scope-label">外部基础库声明，作为证明依赖的边界节点展示。</p>'}`;
  }
  function qualityPage() {
    const a = D.lean.audit || {},
      cat = D.lean.catalog || [],
      safe = cat.filter((d) => d.status === "verified").length;
    const allow = ["propext", "Classical.choice", "Quot.sound"];
    const bad = cat.filter((d) =>
      (d.axioms || []).some((x) => !allow.includes(x)),
    );
    return `<header class="page-heading"><div><p class="eyebrow">EDITION 02 / BUILD EVIDENCE</p><h1>让完成度与证据对应</h1><p>这里分别记录知识内容、Lean 验证和一般理论的覆盖范围。条目数不等同于学院验收的“累计证明规模”。</p></div><a class="button small" href="evidence/build-report.json" download>${icon("download")}构建报告</a></header><div class="quality-grid"><section class="quality-card"><h3>数学知识条目</h3><span class="stat-value">${D.stats.entries}</span><p>${D.stats.completeProofs} 篇完整文字证明；${D.stats.workedExamples} 篇完整算例；其他条目按定义、纲要或综述标注。</p></section><section class="quality-card"><h3>Lean 核验目录</h3><span class="stat-value">${safe}</span><p>以实际 Lean 构建、公理依赖和声明目录为依据。数学一般命题与代数模型的对应单独记录。</p></section><section class="quality-card"><h3>数学配图与公式</h3><span class="stat-value">${D.stats.figures}</span><p>${D.stats.formulas} 个公式片段在构建时排版；配图源文件与每篇 Markdown 一并交付。</p></section></div><h2 style="margin-top:34px;font-size:21px">当前版本的可复现信息</h2><dl class="facts-grid"><dt>版本</dt><dd>TopoAtlas ${e(D.build.version)} · Iteration ${e(D.build.iteration)}</dd><dt>内容构建时间</dt><dd class="mono">${e(D.build.generatedAt)}</dd><dt>内容校验摘要</dt><dd class="mono">${e(D.build.contentHash)}</dd><dt>内容校验</dt><dd>${D.quality.valid === true ? "已通过 JSON Schema、引用关系与数学公式检查" : D.build.partial ? "开发构建：仍可能有未收齐内容" : "详见随附 content-validation.json"}</dd><dt>Lean 工具链</dt><dd class="mono">${e(a.leanVersion || a.lean_version || a.toolchain || "见 lean/lean-toolchain 与审计日志")}</dd><dt>mathlib 版本</dt><dd class="mono">${e(a.mathlibCommit || a.mathlib_commit || "见 lean/lake-manifest.json")}</dd><dt>允许的基础公理</dt><dd class="mono">propext · Classical.choice · Quot.sound</dd><dt>目录中的越界公理</dt><dd>${bad.length ? `${bad.length} 条待处理声明` : "未在核验目录中发现"}${safe ? "" : "（尚无核验声明时不代表已通过审计）"}</dd></dl><h2 style="font-size:21px;margin-top:33px">核心数学主线的当前覆盖范围</h2><div class="table-scroll"><table class="audit-table"><thead><tr><th>证明主线</th><th>本轮实际核验</th><th>仍需发展的部分</th></tr></thead><tbody>${(D.lean.trails || []).map((t) => `<tr><td><a href="#/formal/${e(t.id)}">${e(t.title)}</a><p class="muted">${e(t.scope_label)}</p></td><td>${e(t.scope)}</td><td><ul>${(t.gaps || []).map((g) => `<li>${e(g)}</li>`).join("")}</ul></td></tr>`).join("")}</tbody></table></div><p class="muted">声明目录中包含 ${cat.filter((d) => d.kind === "theorem").length} 条定理、${cat.filter((d) => d.kind === "definition").length} 条定义和 ${cat.filter((d) => d.kind === "structure").length} 个结构、${cat.filter((d) => d.kind === "inductive").length} 个归纳类型。其中 ${cat.filter((d) => d.origin === "mathlib-reuse").length} 条为明确标注的 mathlib 复用桥接。辅助声明数、知识条目数与正式验收中的数学成果数采用不同口径。</p><div class="callout gold"><h3>尚未完成的验收事项</h3><p>本轮有可复查的候选清单和独立编译记录，真实参与者教学试用仍待组织。全体高级定理的完整形式化、累计证明规模的学院口径和形式化条目的正式核定，仍需后续工作。自动化测试不会冒充真实用户试用。</p></div><div class="hero-actions"><a class="button" href="data/concept-graph.json" download>${icon("download")}概念图谱 JSON</a><a class="button" href="data/proof-dependencies.json" download>${icon("download")}Lean 依赖 JSON</a><a class="button" href="data/lean-catalog.json" download>${icon("download")}Lean 声明目录</a></div>`;
  }
  function notebookPage() {
    const saved = notebook.bookmarks.map((id) => byId.get(id)).filter(Boolean),
      recent = notebook.recent.map((id) => byId.get(id)).filter(Boolean);
    const notes = Object.entries(notebook.notes).filter(
      ([id, n]) => byId.has(id) && n.text?.trim(),
    );
    return `<header class="page-heading"><div><p class="eyebrow">YOUR READING</p><h1>留下一条自己的阅读路径</h1><p>收藏、已读状态和笔记保存在此浏览器。导出后可在另一台设备导入；无需账户。</p></div></header><div class="notebook-controls"><button class="button" data-action="export-notebook">${icon("download")}导出阅读记录</button><button class="button" data-action="import-notebook">${icon("file")}导入记录</button><input id="notebook-file" type="file" accept=".json,application/json" hidden></div><div class="section-head"><h2>我的收藏</h2><p>${saved.length} 篇 · 已读 ${notebook.read.filter((id) => byId.has(id)).length} 篇</p></div>${saved.length ? `<div class="entry-list">${saved.map(entryRow).join("")}</div>` : '<div class="empty-state"><h2>从一篇想继续读的文献开始</h2><p>在条目页点击“收藏条目”，它就会出现在这里。</p><a class="button" href="#/library">浏览知识库</a></div>'}<div class="section-head"><h2>我的笔记</h2><p>${notes.length} 篇有笔记</p></div>${notes.map(([id, n]) => `<article class="note-card"><h3><a href="#/entry/${id}?tab=notes">${e(byId.get(id).title)}</a></h3><pre>${e(n.text)}</pre><footer><span>${id}</span><a href="#/entry/${id}?tab=notes">继续编辑</a></footer></article>`).join("") || '<p class="muted">在知识条目的“我的笔记”视图中记录推导和问题。</p>'}${recent.length ? `<div class="section-head"><h2>最近阅读</h2></div><div class="entry-list">${recent.slice(0, 6).map(entryRow).join("")}</div>` : ""}`;
  }
  function notFound(id) {
    return `<div class="empty-state">${icon("file")}<h1>暂未找到这个条目</h1><p>${e(id || "该页面")} 不在当前版本的知识目录中。</p><a class="button" href="#/library">返回知识目录</a></div>`;
  }
  function render() {
    closeSearch(false);
    if (state.graph) {
      state.graph.destroy();
      state.graph = null;
    }
    if (state.readerObserver) {
      state.readerObserver.disconnect();
      state.readerObserver = null;
    }
    const r = parseRoute(),
      [page = "", id] = r.path;
    const old = state.route;
    state.route = r;
    let content,
      active = page,
      crumb;
    if (page === "entry") {
      if (old?.path?.[1] !== id) {
        state.tab = r.query.get("tab") || "text";
        state.articleFormalView = "core";
      }
      if (r.query.get("tab")) state.tab = r.query.get("tab");
      if (!["text", "formal", "relations", "notes"].includes(state.tab))
        state.tab = "text";
      content = article(id);
      active = byId.get(id)?.module;
      crumb = byId.get(id)?.title || "条目";
    } else if (page === "volume") {
      state.library = {
        q: "",
        module: id,
        kind: "all",
        proof: "all",
        formal: "all",
      };
      content = library(id);
      active = id;
      crumb = byModule.get(id)?.title || "数学知识";
    } else if (page === "library") {
      if (old?.path?.[0] !== "library" || old.raw !== r.raw) {
        state.library = {
          q: r.query.get("q") || "",
          module: r.query.get("module") || "all",
          kind: r.query.get("kind") || "all",
          proof: "all",
          formal: "all",
        };
      }
      content = library();
      crumb = "数学知识目录";
    } else if (page === "paths") {
      content = pathsPage(id);
      crumb = id
        ? D.pathways.find((p) => p.id === id)?.title || "研读路线"
        : "研读路线";
    } else if (page === "references") {
      content = referencesPage();
      crumb = "参考文献";
    } else if (page === "lean") {
      if (r.query.has("declaration"))
        state.lean.selected = r.query.get("declaration");
      content = leanPage();
      crumb = "Lean 定理库";
    } else if (page === "formal") {
      content = formalTrailPage(id);
      active = "lean";
      crumb =
        (D.lean.trails || []).find((t) => t.id === id)?.title || "形式化路径";
    } else if (page === "source") {
      content = sourcePage(r.query.get("file"));
      active = "lean";
      crumb = "Lean 源码";
    } else if (page === "graph") {
      state.graphMode = r.query.get("mode") === "proof" ? "proof" : "concept";
      state.graphModule = r.query.get("module") || "all";
      state.graphFocus =
        r.query.get("focus") ||
        (state.graphMode === "proof" && r.query.get("view") !== "all"
          ? "TopoAtlas.ThreeTerm.ChainMap.homotopic_induce_same_map"
          : null);
      state.graphExternal = r.query.get("external") === "1";
      state.graphHops = r.query.get("hops") === "2" ? 2 : 1;
      state.graphRelation = ["all",...Object.keys(relationNames)].includes(r.query.get("relation")) ? r.query.get("relation") : "prerequisite";
      state.graphEdgeKind = ["proof", "type"].includes(r.query.get("kind"))
        ? r.query.get("kind")
        : "all";
      content = graphPage();
      crumb = "知识图谱";
    } else if (page === "acceptance") {
      content = window.TopoAtlasAcceptance.page(D, r.query);
      crumb = "形式化验收";
    } else if (page === "quality") {
      content = qualityPage();
      crumb = "版本与核验";
    } else if (page === "notebook") {
      content = notebookPage();
      crumb = "我的阅读";
    } else if (page === "") {
      content = home();
      crumb = "总览";
    } else {
      content = notFound(page);
      crumb = "页面未找到";
    }
    shell(content, { active, crumb, wide: page === "graph" });
    window.scrollTo({ top: 0, left: 0, behavior: "instant" });
    if (page === "graph") requestAnimationFrame(initGraph);
    if (page === "entry") bindReading();
    if (page === "entry" || page === "formal") {
      const currentHash = location.hash;
      const position = history.state?.topoReading;
      const saved = position?.hash === currentHash ? position : null;
      if (saved) {
        const details = $$("#main .reading-fold, #main details.step-code");
        details.forEach((element,i) => { element.open = saved.open.includes(i); });
      }
      const target = saved?.anchor || r.query.get("section");
      if (target || saved) requestAnimationFrame(() => {
        if (location.hash !== currentHash) return;
        const element = target && document.getElementById(target);
        if (element && !saved) {
          const fold = element.closest(".reading-fold");
          if (fold) fold.open = true;
          element.scrollIntoView({behavior:"instant"});
        } else if (saved) {
          const top = element ? scrollY + element.getBoundingClientRect().top - saved.offset : saved.y;
          window.scrollTo({top, behavior:"instant"});
        }
      });
    }
  }
  function readingScrollBehavior() {
    return window.matchMedia("(prefers-reduced-motion: reduce)").matches
      ? "auto"
      : "smooth";
  }
  function replaceRouteQuery(query) {
    const suffix = query.toString();
    history.replaceState(
      null,
      "",
      `#/${state.route.path.join("/")}${suffix ? "?" + suffix : ""}`,
    );
    state.route = parseRoute();
  }
  function selectArticleTab(id, value) {
    state.tab = value;
    const query = new URLSearchParams(state.route.query);
    query.delete("section");
    if (value === "text") query.delete("tab");
    else query.set("tab", value);
    replaceRouteQuery(query);
    $$(".reader-tab").forEach((t) => {
      const active = t.dataset.value === value;
      t.classList.toggle("active", active);
      t.setAttribute("aria-selected", String(active));
      t.tabIndex = active ? 0 : -1;
    });
    const panel = $("#article-tab-content");
    panel.innerHTML = articleTab(byId.get(id));
    panel.setAttribute("aria-labelledby", `reader-tab-${value}`);
    bindReading();
  }
  function bindReading() {
    const article = $('#article-prose[data-by-section="true"]');
    if (article && !article.querySelector(".reading-fold")) {
      const headings = Array.from(article.querySelectorAll(":scope > h2"));
      for (const [index, heading] of headings.entries()) {
        const fold = document.createElement("details"), summary = document.createElement("summary");
        fold.className = "reading-fold";
        fold.open = index === 0;
        heading.before(fold);
        fold.append(summary);
        summary.append(heading);
        while (fold.nextSibling && fold.nextSibling.nodeName !== "H2") fold.append(fold.nextSibling);
      }
    }
    state.readerObserver?.disconnect();
    state.readerObserver = null;
    if (!("IntersectionObserver" in window) || state.tab !== "text") return;
    state.readerObserver = new IntersectionObserver(
      (items) => {
        for (const item of items)
          if (item.isIntersecting) {
            $$(".toc a").forEach((a) =>
              a.classList.toggle(
                "current",
                a.dataset.target === item.target.id,
              ),
            );
          }
      },
      { rootMargin: "-80px 0px -65% 0px", threshold: 0 },
    );
    $$(".prose h2,.prose h3").forEach((h) => state.readerObserver.observe(h));
  }
  function openSearch() {
    state.searchFocus = document.activeElement;
    $("#overlay-root").innerHTML =
      `<div class="modal-backdrop" data-close-search="true"><section class="search-modal" role="dialog" aria-modal="true" aria-label="搜索知识库"><div class="search-modal-head">${icon("search")}<input id="global-search" type="search" placeholder="定义、定理、中英文名称或知识编号…" aria-label="全文搜索"><button data-action="close-search" aria-label="关闭搜索">Esc</button></div><div class="search-modal-results" id="global-results"></div><footer class="search-modal-foot"><span>全库 ${D.entries.length} 篇 · 支持正文搜索</span><span>Tab 选择 · Enter 打开</span></footer></section></div>`;
    updateGlobal("");
    setTimeout(() => $("#global-search")?.focus(), 0);
  }
  function closeSearch(restore = true) {
    const root = $("#overlay-root"),
      wasOpen = !!root?.firstChild;
    if (root) root.innerHTML = "";
    if (restore && wasOpen && state.searchFocus?.isConnected)
      state.searchFocus.focus();
  }
  function updateGlobal(q) {
    const matches = search(q, 12);
    $("#global-results").innerHTML =
      matches
        .map(
          (x) =>
            `<a class="search-modal-item" href="#/entry/${x.id}"><h3><span class="entry-id">${x.id}</span>${e(x.title)}</h3><p>${e(x.titleEn)} · ${e(x.summary)}</p></a>`,
        )
        .join("") ||
      '<div class="empty-state" style="border:0"><p>没有找到结果。试试“杯积”“duality”或一个知识编号。</p></div>';
  }
  function downloadText(name, text, type = "text/plain;charset=utf-8") {
    const blob = new Blob([text], { type }),
      url = URL.createObjectURL(blob),
      a = document.createElement("a");
    a.href = url;
    a.download = name;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 5000);
  }
  function downloadJson(name, value) {
    downloadText(
      name,
      JSON.stringify(value, null, 2),
      "application/json;charset=utf-8",
    );
  }
  async function copy(text) {
    try {
      await navigator.clipboard.writeText(text);
      notify("已复制到剪贴板");
    } catch {
      const a = document.createElement("textarea");
      a.value = text;
      document.body.appendChild(a);
      a.select();
      const ok = document.execCommand("copy");
      a.remove();
      notify(ok ? "已复制到剪贴板" : "请手动选择并复制代码。");
    }
  }
  function updateLibrary() {
    const box = $("#library-results");
    if (box) box.innerHTML = libraryResults();
  }
  // Save this specific history entry before following a term or declaration.
  // A fresh visit to the same article still starts at its heading.
  document.addEventListener("click", event => {
    if (!["entry","formal"].includes(state.route?.path[0]) || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    const link = event.target.closest('a[href^="#/"]');
    if (!link || link.target === "_blank" || link.hasAttribute("data-action") || link.hash === location.hash) return;
    const headings = $$("#main .prose h2[id], #main .prose h3[id], #main .proof-step[id]");
    const heading = headings.filter(h => h.getClientRects().length && h.getBoundingClientRect().top <= 140).at(-1);
    const open = $$("#main .reading-fold, #main details.step-code").flatMap((d,i) => d.open ? [i] : []);
    history.replaceState({...history.state, topoReading:{hash:location.hash, y:scrollY, anchor:heading?.id,
      offset:heading?.getBoundingClientRect().top, open}}, "");
  }, true);

  document.addEventListener("click", async (event) => {
    if (event.target.closest(".skip-link")) {
      event.preventDefault();
      $("#main")?.focus();
      return;
    }
    const button = event.target.closest("[data-action]");
    if (event.target.dataset.closeSearch === "true") {
      closeSearch();
      return;
    }
    if (!button) return;
    const a = button.dataset.action;
    if (a === "search") {
      openSearch();
      return;
    }
    if (a === "close-search") {
      closeSearch();
      return;
    }
    if (a === "menu") {
      $("#sidebar").classList.toggle("open");
      const existing = $(".sidebar-backdrop");
      if (existing) existing.remove();
      else {
        const el = document.createElement("div");
        el.className = "sidebar-backdrop";
        el.onclick = () => {
          $("#sidebar").classList.remove("open");
          el.remove();
        };
        $("#app").appendChild(el);
      }
      return;
    }
    if (a === "theme") {
      document.documentElement.dataset.theme =
        document.documentElement.dataset.theme === "dark" ? "light" : "dark";
      try {
        localStorage.setItem(
          "topoatlas.theme",
          document.documentElement.dataset.theme,
        );
      } catch {}
      button.innerHTML = icon(
        document.documentElement.dataset.theme === "dark" ? "sun" : "moon",
      );
      if (state.route.path[0] === "graph" && state.graphMode === "proof") initGraph();
      return;
    }
    if (a === "bookmark" || a === "mark-read") {
      const id = button.dataset.id,
        key = a === "bookmark" ? "bookmarks" : "read";
      notebook[key] = notebook[key].includes(id)
        ? notebook[key].filter((x) => x !== id)
        : [...notebook[key], id];
      saveNotebook();
      const count = $('#sidebar a[href="#/notebook"] .mini-count');
      if (count) count.textContent = bookmarkCount();
      const on = notebook[key].includes(id);
      button.classList.toggle("active", on);
      button.setAttribute("aria-pressed", String(on));
      button.innerHTML =
        icon(a === "bookmark" ? "bookmark" : "check") +
        (a === "bookmark"
          ? on
            ? "已收藏"
            : "收藏条目"
          : on
            ? "已读完"
            : "标记读完");
      notify(
        on
          ? a === "bookmark"
            ? "已加入我的收藏"
            : "已标记读完"
          : a === "bookmark"
            ? "已取消收藏"
            : "已取消已读状态",
      );
      return;
    }
    if (a === "article-tab") {
      selectArticleTab(button.dataset.id, button.dataset.value);
      return;
    }
    if (a === "formal-view") {
      state.articleFormalView = button.dataset.value;
      $("#article-tab-content").innerHTML = articleTab(
        byId.get(button.dataset.id),
      );
      return;
    }
    if (a === "section-reading") {
      const query = new URLSearchParams(state.route.query);
      if (query.get("reading") === "steps") query.delete("reading");
      else query.set("reading","steps");
      replaceRouteQuery(query);
      $("#article-tab-content").innerHTML = articleTab(byId.get(state.route.path[1]));
      bindReading();
      $('[data-action="section-reading"]').focus({preventScroll:true});
      return;
    }
    if (a === "toc") {
      event.preventDefault();
      if (state.tab !== "text") selectArticleTab(state.route.path[1], "text");
      const query = new URLSearchParams(state.route.query);
      query.set("section", button.dataset.target);
      replaceRouteQuery(query);
      const heading = document.getElementById(button.dataset.target);
      const fold = heading?.closest(".reading-fold");
      if (fold) fold.open = true;
      heading?.scrollIntoView({ behavior: readingScrollBehavior(), block: "start" });
      return;
    }
    if (a === "jump") {
      event.preventDefault();
      document
        .getElementById(button.dataset.target)
        ?.scrollIntoView({ behavior: readingScrollBehavior(), block: "start" });
      return;
    }
    if (a === "print") {
      window.print();
      return;
    }
    if (a === "font-larger" || a === "font-smaller") {
      readSize = Math.max(
        15,
        Math.min(23, readSize + (a === "font-larger" ? 1 : -1)),
      );
      document.documentElement.style.setProperty(
        "--read-size",
        `${readSize}px`,
      );
      storage.set("readSize", readSize);
      notify(`阅读字号 ${readSize}px`);
      return;
    }
    if (a === "filter-kind") {
      state.library.kind = button.dataset.value;
      $$('[data-action="filter-kind"]').forEach((t) => {
        t.classList.toggle("active", t.dataset.value === state.library.kind);
        t.setAttribute(
          "aria-pressed",
          String(t.dataset.value === state.library.kind),
        );
      });
      updateLibrary();
      return;
    }
    if (a === "reset-filters") {
      state.library = {
        q: "",
        module: state.route.path[0] === "volume" ? state.route.path[1] : "all",
        kind: "all",
        proof: "all",
        formal: "all",
      };
      if ($("#library-search")) $("#library-search").value = "";
      for (const id of ["module", "proof", "formal"]) {
        const el = $("#library-" + id);
        if (el) el.value = state.library[id];
      }
      $$('[data-action="filter-kind"]').forEach((t) =>
        t.classList.toggle("active", t.dataset.value === "all"),
      );
      updateLibrary();
      return;
    }
    if (a === "lean-select") {
      state.lean.selected = button.dataset.name;
      $$('[data-action="lean-select"]').forEach((t) => {
        t.classList.toggle("active", t.dataset.name === state.lean.selected);
        t.setAttribute(
          "aria-pressed",
          String(t.dataset.name === state.lean.selected),
        );
      });
      const d = D.lean.catalog.find(
        (x) => (x.declaration || x.name) === state.lean.selected,
      );
      $("#lean-details").innerHTML = leanDetail(d);
      return;
    }
    if (a === "download-source") {
      const file = D.lean.files.find((x) => x.path === button.dataset.file);
      if (file) downloadText(file.path.split("/").at(-1), file.content);
      return;
    }
    if (a === "copy-source") {
      const f = D.lean.files.find((x) => x.path === button.dataset.file);
      if (f) await copy(f.content);
      return;
    }
    if (a === "graph-mode") {
      if (button.dataset.value === state.graphMode) return;
      const workspace = $("#graph-workspace");
      if (document.fullscreenElement === workspace) await document.exitFullscreen();
      workspace.classList.remove("is-expanded");
      state.graphMode = button.dataset.value;
      state.graphModule = "all";
      $("#graph-module").value = "all";
      state.graphFocus =
        state.graphMode === "proof"
          ? "TopoAtlas.ThreeTerm.ChainMap.homotopic_induce_same_map"
          : null;
      $$('[data-action="graph-mode"]').forEach(b => {
        const active = b.dataset.value === state.graphMode;
        b.classList.toggle("active", active);
        b.setAttribute("aria-pressed", String(active));
      });
      initGraph();
      return;
    }
    if (a === "graph-volume") {
      state.graphModule = state.graphModule === button.dataset.id ? "all" : button.dataset.id;
      $("#graph-module").value = state.graphModule;
      state.graphFocus = null;
      initGraph();
      return;
    }
    if (a === "graph-trace") {
      const id = button.dataset.id;
      if (state.graphFocus || !state.graph?.nodes.has(id)) {
        if (state.graphModule !== byId.get(id)?.module) state.graphModule = "all";
        $("#graph-module").value = state.graphModule;
        state.graphFocus = id;
        initGraph();
      } else showStar(id, true);
      return;
    }
    if (a === "graph-motion" && state.graphMode === "concept") {
      state.graph?.setMotion(!state.graph.playing);
      return;
    }
    if (a === "graph-expand") {
      const workspace = $("#graph-workspace");
      if (document.fullscreenElement === workspace) await document.exitFullscreen();
      else if (workspace.classList.contains("is-expanded")) workspace.classList.remove("is-expanded");
      else {
        try { await workspace.requestFullscreen(); }
        catch { workspace.classList.add("is-expanded"); }
      }
      updateExpandControl();
      return;
    }
    if (a === "graph-clear") {
      state.graphFocus = null;
      state.graphModule = "all";
      $("#graph-module").value = "all";
      initGraph();
      return;
    }
    if (a === "graph-focus") {
      state.graphFocus = button.dataset.id;
      initGraph();
      return;
    }
    if (a === "graph-fit") {
      if (state.graphMode === "concept") state.graph?.fit();
      else state.graph?.fit(undefined, 42);
      return;
    }
    if (a === "graph-in" || a === "graph-out") {
      if (state.graphMode === "concept") state.graph?.zoomBy(a === "graph-in" ? 1.3 : 1 / 1.3);
      else if (state.graph)
        state.graph.zoom({
          level: state.graph.zoom() * (a === "graph-in" ? 1.3 : 0.77),
          renderedPosition: {
            x: state.graph.width() / 2,
            y: state.graph.height() / 2,
          },
        });
      return;
    }
    if (a === "export-graph") {
      downloadJson(
        state.graphMode === "proof"
          ? "TopoAtlas-Proof-Dependencies.json"
          : "TopoAtlas-Knowledge-Graph.json",
        state.graphMode === "proof" ? D.lean.graph : D.graph,
      );
      return;
    }
    if (a === "export-notebook") {
      downloadJson("TopoAtlas-Reading-Notes.json", {
        ...notebook,
        version: 1,
        exportedAt: new Date().toISOString(),
      });
      notify("阅读记录已导出");
      return;
    }
    if (a === "import-notebook") {
      $("#notebook-file")?.click();
      return;
    }
  });
  document.addEventListener("input", (event) => {
    if (event.target.id === "global-search") updateGlobal(event.target.value);
    if (event.target.id === "library-search") {
      state.library.q = event.target.value;
      updateLibrary();
    }
    if (event.target.id === "lean-search") {
      state.lean.q = event.target.value;
      updateLean();
    }
    if (event.target.id === "entry-note") {
      const id = event.target.dataset.id,
        text = event.target.value;
      notebook.notes[id] = { text, updatedAt: new Date().toISOString() };
      clearTimeout(state.noteTimer);
      state.noteTimer = setTimeout(() => {
        saveNotebook();
        if ($("#note-status"))
          $("#note-status").textContent = "已保存到此浏览器";
      }, 250);
    }
  });
  document.addEventListener("change", async (event) => {
    if (event.target.id === "lean-module" || event.target.id === "lean-kind") {
      state.lean[event.target.id.slice(5)] = event.target.value;
      updateLean();
    }
    if (/^library-(module|proof|formal)$/.test(event.target.id)) {
      state.library[event.target.id.slice(8)] = event.target.value;
      updateLibrary();
    }
    if (event.target.id === "graph-focus-select") {
      state.graphFocus = event.target.value || null;
      initGraph();
    }
    if (event.target.id === "graph-hops") {
      state.graphHops = Number(event.target.value);
      if (!state.graphFocus && state.graphMode === "concept") state.graphFocus = state.graph?.selected || null;
      initGraph();
    }
    if (event.target.id === "graph-external") {
      state.graphExternal = event.target.checked;
      initGraph();
    }
    if (event.target.id === "graph-edge-kind") {
      if (state.graphMode === "proof") state.graphEdgeKind = event.target.value;
      else state.graphRelation = event.target.value;
      initGraph();
    }
    if (event.target.id === "graph-module") {
      state.graphModule = event.target.value;
      state.graphFocus = null;
      initGraph();
    }
    if (event.target.id === "notebook-file") {
      const f = event.target.files?.[0];
      if (!f) return;
      if (f.size > 2 * 1024 * 1024) {
        notify("文件超过 2 MB，未导入。");
        return;
      }
      try {
        const n = JSON.parse(await f.text());
        notebook = Core.mergeNotebook(notebook, n, new Set(byId.keys()));
        saveNotebook();
        render();
        notify("已合并导入阅读记录");
      } catch {
        notify("无法识别这个阅读记录文件，原有数据未清空。");
      }
    }
  });
  document.addEventListener("keydown", (event) => {
    if (
      event.target.matches(".reader-tab") &&
      ["ArrowLeft", "ArrowRight", "Home", "End"].includes(event.key)
    ) {
      event.preventDefault();
      const tabs = $$(".reader-tab"),
        i = tabs.indexOf(event.target),
        next =
          event.key === "Home"
            ? 0
            : event.key === "End"
              ? tabs.length - 1
              : (i + (event.key === "ArrowRight" ? 1 : -1) + tabs.length) %
                tabs.length;
      tabs[next].focus();
      tabs[next].click();
      return;
    }
    if ((event.metaKey || event.ctrlKey) && event.key.toLowerCase() === "k") {
      event.preventDefault();
      openSearch();
    }
    if (event.key === "Escape") {
      $("#graph-workspace.is-expanded")?.classList.remove("is-expanded");
      updateExpandControl();
      closeSearch();
      $("#sidebar")?.classList.remove("open");
      $(".sidebar-backdrop")?.remove();
    }
    if (event.key === "Enter" && event.target.id === "global-search") {
      $("#global-results a")?.click();
    }
    if (event.key === "Tab" && $(".search-modal")) {
      const items = $$("input,button,a", $(".search-modal"));
      const first = items[0],
        last = items.at(-1);
      if (event.shiftKey && document.activeElement === first) {
        event.preventDefault();
        last.focus();
      } else if (!event.shiftKey && document.activeElement === last) {
        event.preventDefault();
        first.focus();
      }
    }
  });
  let printFolds;
  window.addEventListener("beforeprint", () => {
    if (printFolds) return;
    printFolds = $$("#article-prose .reading-fold:not([open])");
    for (const fold of printFolds) fold.open = true;
  });
  window.addEventListener("afterprint", () => {
    for (const fold of printFolds || []) fold.open = false;
    printFolds = undefined;
  });
  window.addEventListener("hashchange", render);
  render();
})();
