/* Formal acceptance views use the same audited declarations as the code reader. */
(() => {
  "use strict";
  const escape = text => String(text ?? "").replace(/[&<>"']/g, c => ({
    "&":"&amp;", "<":"&lt;", ">":"&gt;", '"':"&quot;", "'":"&#39;",
  })[c]);
  const link = (name, label) => `<a href="#/lean?declaration=${encodeURIComponent(name)}">${escape(label || name)}</a>`;

  function dependencyClosure(data, name) {
    const closure = data.acceptance.closures.find(item => item.declaration === name);
    if (!closure) return "";
    const names = new Set(data.lean.catalog.map(d => d.declaration));
    function group(title, route) {
      const rows = route.project.map(n => names.has(n) ? link(n) : escape(n));
      return `<details><summary>${escape(title)} · 项目 ${rows.length} 个，外部叶节点 ${route.external_leaves.length} 个</summary>
        <h4>项目声明与编译器生成的辅助常量</h4><ul class="closure-names">${rows.map(x => `<li>${x}</li>`).join("")}</ul>
        <h4>外部引用边界</h4><ul class="closure-names">${route.external_leaves.map(n => `<li>${escape(n)}</li>`).join("")}</ul></details>`;
    }
    return `<section class="closure-panel"><h3>传递依赖</h3><p>沿编译环境中的常量引用递归展开，遇到 Lean 和 mathlib 声明时记录名称。公理审计另行遍历完整依赖。</p>
      ${group("只沿证明项",closure.proof_only)}${group("沿类型和证明项",closure.type_and_proof)}</section>`;
  }

  function page(data, query) {
    const {summary, candidates} = data.acceptance;
    const status = query.get("status") || "all", module = query.get("module") || "";
    const names = new Map(data.lean.catalog.map(d => [d.declaration,d]));
    const titles = new Map(data.modules.map(m => [m.id,m.title]));
    const visible = candidates.filter(r => (!module || r.module === module) &&
      (status === "all" || (status === "core" ? r.core : r.status === status)));
    function filterUrl(nextStatus, nextModule) {
      const p = new URLSearchParams();
      if (nextStatus !== "all") p.set("status",nextStatus);
      if (nextModule) p.set("module",nextModule);
      return "#/acceptance" + (p.size ? "?" + p : "");
    }
    const tabs = [["all","全部"],["core","核心主线"],["verified","已核验"],["open","待证明"]];
    return `<header class="page-heading"><div><p class="eyebrow">FORMALIZATION REGISTER</p>
      <h1>形式化验收清单</h1><p>按数学命题核对中文证明、Lean 类型、源码和公理依赖。学院确认记录单独列出。</p></div>
      <a class="button small" href="evidence/acceptance-catalog.json" download>下载完整清单</a></header>
      <div class="acceptance-stats">${[[summary.candidates,"数学候选"],[summary.strictly_verified_candidates,"严格核验"],
        [summary.lean_theorems,"Lean 定理"],[summary.faculty_acceptances_recorded,"学院签署记录"]].map(([n,t])=>
        `<div><strong>${n}</strong><span>${t}</span></div>`).join("")}</div>
      <p class="acceptance-count">${summary.knowledge_entries} 篇知识正文 · ${summary.explicit_lean_declarations} 条显式声明。
      严格核验 ${summary.verified_fraction.numerator} / ${summary.verified_fraction.denominator} 个候选，其中 ${summary.checked_construction_only_candidates} 项核验的是定义或数学构造。
      学院累计证明规模的计数口径待确认。</p>
      <details class="closure-panel"><summary>编译记录与源码来源</summary><p>Lean ${escape(summary.lean_version)} · mathlib <code>${escape(summary.mathlib_commit)}</code>。构建与公理审计于 <time>${escape(summary.audit_finished_at.slice(0,19).replace("T"," "))} UTC</time> 完成。</p>
      <p>显式声明中，${summary.project_authored_declarations} 条在项目中实现，${summary.mathlib_reuse_bridges} 条登记为 mathlib 复用或移植。每个候选可进一步查看所用的声明和范围。</p>
      <p><a href="evidence/lean-verification.json">下载编译审计</a> · <a href="evidence/lean-independent-verification.json">下载独立复验</a></p></details>
      <nav class="acceptance-tabs" aria-label="核验状态">${tabs.map(([id,t])=>
        `<a href="${filterUrl(id,module)}" ${status === id ? 'aria-current="page"' : ""}>${t}</a>`).join("")}</nav>
      <nav class="acceptance-volumes" aria-label="按卷筛选"><a href="${filterUrl(status,"")}" ${module ? "" : 'aria-current="page"'}>六卷</a>
        ${data.modules.map(m=>`<a href="${filterUrl(status,m.id)}" ${module === m.id ? 'aria-current="page"' : ""}>${escape(m.title)}</a>`).join("")}</nav>
      <div class="register-list">${visible.map(r => {
        const verified = r.status === "verified";
        return `<details class="register-row"><summary><span class="register-id">${escape(r.candidate_id)}</span><span><small>${escape(titles.get(r.module))} · ${escape(r.knowledge_id)}</small><strong>${escape(r.title)}</strong></span>
          <span class="badge ${verified?"green":"gold"}">${verified?"已核验":"待证明"}</span></summary>
          <div class="register-body"><a href="#/entry/${escape(r.knowledge_id)}">阅读中文定理与证明</a>
          ${(r.core_trails||[]).map(t=>`<a href="#/formal/${escape(t)}">逐步阅读核心证明</a>`).join("")}
          <p>${escape(verified?r.scope:r.target_statement)}</p>${verified?"":`<p>适用条件　${escape(r.scope)}</p><p>待完成　${escape(r.obstacle)}</p>`}${verified?`<p>传递公理依赖　<code>${escape(r.axioms.join(", ")||"无")}</code></p>`:""}
          ${(r.declarations||[]).map(n=>{const d=names.get(n);return `<div class="register-decl"><h4>${link(n)}</h4>
            <p>${escape(d.source)} 第 ${d.line} 行 · ${d.origin==="mathlib-reuse"?"mathlib 复用":"项目实现"}</p><p>${escape(d.origin_note)}</p>
            <pre class="code-view"><code>${escape(d.statement)}</code></pre></div>`;}).join("")}</div></details>`;
      }).join("")||'<p class="empty-state">本卷在此状态下没有候选。</p>'}</div>`;
  }
  window.TopoAtlasAcceptance = {page, dependencyClosure};
})();
