/* Perspective view of the knowledge graph on S¹ × S¹. Angles identify a
   fixed location for each entry, even when a volume or neighborhood is filtered. */
(() => {
  "use strict";
  const TAU = 2 * Math.PI, major = 2.22, minor = 0.72, eye = 10;
  const columns = 96, rows = 28;
  const palette = ["#80c1ff", "#6ce0b2", "#b09bff", "#f6bd79", "#fb95ae", "#70dbe6"];
  const incoming = "#77e4cc", outgoing = "#ffc786";
  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const angleBetween = (a, b) => Math.atan2(Math.sin(b - a), Math.cos(b - a));
  function point(u, v, lift = 0) {
    const tube = minor + lift, ring = major + tube * Math.cos(v);
    return { x: ring * Math.cos(u), y: tube * Math.sin(v), z: ring * Math.sin(u) };
  }
  function distribute(nodes, modules) {
    const locations = new Map();
    modules.forEach((module, m) => {
      const group = nodes.filter(n => n.module === module.id).sort((a, b) => a.id.localeCompare(b.id));
      group.forEach((n, i) => {
        const u = TAU * (m + (i + 0.5) / group.length) / modules.length;
        const v = TAU * (i * 0.38196601125 + m * 0.17 + 0.12);
        locations.set(n.id, { u, v, position: point(u, v, 0.025), color: palette[m % palette.length] });
      });
    });
    return locations;
  }
  function edgePath(a, b) {
    const du = angleBetween(a.u, b.u), dv = angleBetween(a.v, b.v);
    const steps = 6 + Math.ceil((Math.abs(du) + Math.abs(dv)) * 5);
    return Array.from({ length: steps + 1 }, (_, i) => {
      const t = i / steps;
      return point(a.u + du * t, a.v + dv * t, 0.025 + 0.09 * Math.sin(Math.PI * t));
    });
  }
  function randomSequence(seed) {
    return () => {
      seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
      return seed / 4294967296;
    };
  }
  const mesh = Array.from({ length: columns }, (_, i) =>
    Array.from({ length: rows }, (_, j) => point(TAU * i / columns, TAU * j / rows)));
  const random = randomSequence(1919);
  const sky = Array.from({ length: 240 }, () => ({ x: random(), y: random(), light: random() }));
  const dust = Array.from({ length: 2100 }, () => {
    const u = TAU * random();
    return { p: point(u, TAU * random(), (random() - 0.35) * 0.05), sector: u / TAU, light: random() };
  });
  function projector(yaw, pitch, scale, cx, cy) {
    const c = Math.cos(yaw), s = Math.sin(yaw), a = Math.cos(pitch), b = Math.sin(pitch);
    const roll = -0.18, cr = Math.cos(roll), sr = Math.sin(roll);
    return p => {
      const x = p.x * c - p.z * s, z0 = p.x * s + p.z * c;
      const y = z0 * b - p.y * a, z = z0 * a + p.y * b;
      const k = scale * eye / (eye - z);
      return { x: cx + (x * cr - y * sr) * k, y: cy + (x * sr + y * cr) * k, z };
    };
  }
  const homeYaw = -0.42, homePitch = 0.75;
  const homeView = mesh.flat().map(projector(homeYaw, homePitch, 1, 0, 0));
  const bounds = values => [Math.min(...values), Math.max(...values)];
  const [left, right] = bounds(homeView.map(p => p.x));
  const [top, bottom] = bounds(homeView.map(p => p.y));

  class TorusGraph {
    constructor(scene, { graph, modules, view, moduleId, onSelect, onZoom }) {
      this.scene = scene;
      this.canvas = scene.querySelector("canvas");
      this.ctx = this.canvas.getContext("2d");
      this.fontFamily = getComputedStyle(scene).fontFamily;
      this.modules = modules;
      this.moduleId = moduleId;
      this.focus = view.focus;
      this.onSelect = onSelect;
      this.onZoom = onZoom;
      this.zoom = 1;
      this.pan = { x: 0, y: 0 };
      this.pointers = new Map();
      this.events = new AbortController();
      const positions = distribute(graph.nodes, modules);
      const layer = scene.querySelector(".torus-stars");
      this.nodes = new Map(view.nodes.map(n => {
        const button = document.createElement("button");
        button.type = "button";
        button.className = "torus-star";
        button.dataset.node = n.id;
        button.tabIndex = -1;
        button.setAttribute("aria-label", n.id + " · " + n.title);
        button.setAttribute("aria-pressed", "false");
        const label = document.createElement("span");
        label.className = "star-label";
        button.append(label);
        layer.append(button);
        const star = { ...n, ...positions.get(n.id), button, label, degree: 0, neighbors: new Set() };
        button.style.setProperty("--star", star.color);
        return [n.id, star];
      }));
      this.edges = view.edges.map(edge => {
        const from = this.nodes.get(edge.source), to = this.nodes.get(edge.target);
        from.neighbors.add(to.id);
        to.neighbors.add(from.id);
        from.degree++;
        to.degree++;
        return { from, to, path: edgePath(from, to) };
      });
      this.rank = [...this.nodes.values()].sort((a, b) => b.degree - a.degree || a.id.localeCompare(b.id));
      this.anchorIds = new Set(modules.map(m => this.rank.find(n => n.module === m.id)?.id));
      for (const n of this.nodes.values()) n.button.classList.toggle("star-beacon", this.anchorIds.has(n.id));
      this.resize();
      this.fit();
      this.bind();
      this.observer = new ResizeObserver(() => this.resize());
      this.observer.observe(scene);
    }
    destroy() {
      this.events.abort();
      this.observer.disconnect();
      cancelAnimationFrame(this.frame);
      this.scene.replaceChildren();
    }
    invalidate() {
      if (!this.frame) this.frame = requestAnimationFrame(() => { this.frame = 0; this.draw(); });
    }
    resize() {
      const w = this.scene.clientWidth, h = this.scene.clientHeight;
      if (!w || !h) return;
      if (this.w) {
        this.pan.x *= w / this.w;
        this.pan.y *= h / this.h;
      }
      this.w = w; this.h = h;
      this.ratio = Math.min(window.devicePixelRatio || 1, 2);
      this.canvas.width = Math.round(w * this.ratio);
      this.canvas.height = Math.round(h * this.ratio);
      const side = clamp(w * 0.035, 12, 34), head = w < 600 ? 64 : 48, foot = 51;
      this.base = Math.min((w - 2 * side) / (right - left), (h - head - foot) / (bottom - top));
      this.cx = w / 2 - this.base * (left + right) / 2;
      this.cy = (h + head - foot) / 2 - this.base * (top + bottom) / 2;
      this.invalidate();
    }
    project() {
      return projector(this.yaw, this.pitch, this.base * this.zoom, this.cx + this.pan.x, this.cy + this.pan.y);
    }
    fit() {
      this.yaw = homeYaw; this.pitch = homePitch;
      this.pan = { x: 0, y: 0 }; this.zoom = 1;
      if ((this.focus || this.moduleId !== "all") && this.nodes.size && this.w) {
        const first = this.nodes.get(this.focus) || this.rank[0];
        this.yaw = Math.PI / 2 - first.u;
        const project = this.project();
        const pts = [...this.nodes.values()].map(n => project(n.position));
        const xs = pts.map(p => p.x), ys = pts.map(p => p.y);
        const left = Math.min(...xs), right = Math.max(...xs), top = Math.min(...ys), bottom = Math.max(...ys);
        this.zoom = clamp(Math.min((this.w - 64) / Math.max(1, right - left), (this.h - 144) / Math.max(1, bottom - top)), 0.75, 2.6);
        this.pan.x = this.w / 2 - this.cx - ((left + right) / 2 - this.cx) * this.zoom;
        this.pan.y = this.h / 2 - this.cy - ((top + bottom) / 2 - this.cy) * this.zoom;
      }
      this.onZoom(this.zoom);
      this.invalidate();
    }
    zoomBy(factor, x = this.w / 2, y = this.h / 2) {
      const next = clamp(this.zoom * factor, 0.55, 8), change = next / this.zoom;
      this.pan.x = (this.pan.x + this.cx - x) * change + x - this.cx;
      this.pan.y = (this.pan.y + this.cy - y) * change + y - this.cy;
      this.zoom = next;
      this.onZoom(next);
      this.invalidate();
    }
    select(id, center = false) {
      const n = this.nodes.get(id);
      if (!n) return;
      this.selected = id;
      if (center) {
        if (this.zoom < 1.4) this.zoomBy(1.4 / this.zoom);
        const p = this.project()(n.position);
        this.pan.x += this.w / 2 - p.x;
        this.pan.y += this.h / 2 - p.y;
      }
      this.invalidate();
    }
    draw() {
      if (!this.w || !this.h) return;
      const project = this.project(), ctx = this.ctx;
      if (ctx) {
        ctx.setTransform(this.ratio, 0, 0, this.ratio, 0, 0);
        ctx.clearRect(0, 0, this.w, this.h);
        this.drawSurface(ctx, project);
      }
      const active = this.nodes.get(this.selected || this.hovered);
      if (ctx) {
        for (const edge of this.edges) {
          if (active && (edge.from === active || edge.to === active)) continue;
          this.drawEdge(ctx, project, edge, active ? 0.055 : 0.26);
        }
        if (active) {
          for (const edge of this.edges) {
            if (edge.from === active || edge.to === active) this.drawEdge(ctx, project, edge, 0.96, edge.to === active ? incoming : outgoing);
          }
        }
        ctx.globalAlpha = 1;
      }
      const tabId = this.selected || this.focus || this.rank[0]?.id;
      for (const n of this.nodes.values()) {
        const p = project(n.position);
        n.screen = p;
        const hidden = p.x < -12 || p.y < -12 || p.x > this.w + 12 || p.y > this.h + 12;
        n.button.hidden = hidden;
        if (hidden) continue;
        const near = !active || n === active || active.neighbors.has(n.id) || n.id === this.selected;
        const light = near ? clamp(0.79 + p.z * 0.092, 0.52, 1) : 0.32;
        n.button.style.transform = "translate3d(" + p.x.toFixed(1) + "px," + p.y.toFixed(1) + "px,0)";
        n.button.style.zIndex = n === active ? 160 : n.id === this.selected ? 150 : Math.round(55 + p.z * 9);
        n.button.style.setProperty("--light", light.toFixed(2));
        n.button.style.setProperty("--core", (4.7 + Math.min(n.degree, 12) * 0.21 + p.z * 0.31 + Math.min(this.zoom, 3) * 0.6).toFixed(1) + "px");
        n.button.classList.toggle("is-selected", n.id === this.selected);
        n.button.classList.toggle("is-hovered", n.id === this.hovered);
        n.button.setAttribute("aria-pressed", String(n.id === this.selected));
        n.button.tabIndex = n.id === tabId ? 0 : -1;
      }
      this.labels(active);
    }
    drawSurface(ctx, project) {
      ctx.fillStyle = "#dbefff";
      for (const s of sky) {
        ctx.globalAlpha = 0.12 + s.light * 0.52;
        const x = s.x * this.w, y = s.y * this.h, size = s.light > 0.92 ? 1.6 : 0.9;
        ctx.fillRect(x, y, size, size);
        if (s.light > 0.98) {
          ctx.globalAlpha = 0.18;
          ctx.fillRect(x - 2, y + 0.5, 6, 0.6); ctx.fillRect(x + 0.5, y - 2, 0.6, 6);
        }
      }
      const grid = mesh.map(col => col.map(project));
      const sectors = this.modules.length;
      for (let i = 0; i < columns; i++) {
        const sector = Math.floor(i * sectors / columns), color = palette[sector % palette.length];
        const bright = this.moduleId === "all" || this.modules[sector].id === this.moduleId;
        const a = grid[i], b = grid[(i + 1) % columns];
        ctx.fillStyle = ctx.strokeStyle = color;
        ctx.lineWidth = Math.min(1.3, 0.65 * Math.sqrt(this.zoom));
        for (let j = 0; j < rows; j++) {
          const k = (j + 1) % rows;
          const near = clamp((a[j].z + 3) / 6, 0, 1);
          // Fill the visible side of the shell. The lattice and the dust
          // stay translucent, so the inner circle remains visible on rotation.
          const facing = (b[j].x - a[j].x) * (a[k].y - a[j].y) - (b[j].y - a[j].y) * (a[k].x - a[j].x);
          if (facing > 0) {
            ctx.globalAlpha = (0.028 + near * 0.085) * (bright ? 1 : 0.24);
            ctx.beginPath(); ctx.moveTo(a[j].x, a[j].y); ctx.lineTo(b[j].x, b[j].y);
            ctx.lineTo(b[k].x, b[k].y); ctx.lineTo(a[k].x, a[k].y); ctx.fill();
          }
          if (j % 4 === 0 || i % 3 === 0) {
            ctx.globalAlpha = (0.07 + 0.22 * near) * (bright ? 1 : 0.27);
            ctx.beginPath();
            if (j % 4 === 0) { ctx.moveTo(a[j].x, a[j].y); ctx.lineTo(b[j].x, b[j].y); }
            if (i % 3 === 0) { ctx.moveTo(a[j].x, a[j].y); ctx.lineTo(a[k].x, a[k].y); }
            ctx.stroke();
          }
        }
      }
      for (const d of dust) {
        const p = project(d.p), sector = Math.floor(d.sector * sectors);
        const bright = this.moduleId === "all" || this.modules[sector].id === this.moduleId;
        ctx.fillStyle = palette[sector % palette.length];
        ctx.globalAlpha = clamp(0.22 + p.z * 0.055 + d.light * 0.33, 0.08, 0.8) * (bright ? 1 : 0.25);
        const size = (0.58 + d.light * 0.59) * Math.min(1.6, Math.sqrt(this.zoom));
        ctx.fillRect(p.x, p.y, size, size);
      }
    }
    drawEdge(ctx, project, edge, opacity, highlight) {
      const points = edge.path.map(project);
      ctx.globalAlpha = opacity;
      ctx.lineWidth = highlight ? 1.8 : 0.85;
      ctx.strokeStyle = highlight || edge.from.color;
      ctx.beginPath();
      ctx.moveTo(points[0].x, points[0].y);
      for (let i = 1; i < points.length; i++) ctx.lineTo(points[i].x, points[i].y);
      ctx.stroke();
      if (!highlight) return;
      const i = Math.floor((points.length - 1) * 0.73), a = points[i - 1], b = points[i];
      const len = Math.hypot(b.x - a.x, b.y - a.y);
      if (len < 0.02) return;
      const dx = (b.x - a.x) / len, dy = (b.y - a.y) / len;
      ctx.fillStyle = highlight;
      ctx.beginPath(); ctx.moveTo(b.x + dx * 4, b.y + dy * 4);
      ctx.lineTo(b.x - dx * 4 - dy * 3, b.y - dy * 4 + dx * 3);
      ctx.lineTo(b.x - dx * 4 + dy * 3, b.y - dy * 4 - dx * 3); ctx.fill();
    }
    labels(active) {
      // Keep all text in screen pixels. More labels fit as the reader zooms in.
      const prioritized = new Set([active, this.nodes.get(this.hovered), ...this.rank.filter(n => active?.neighbors.has(n.id)),
        ...this.rank.filter(n => this.anchorIds.has(n.id)), ...this.rank]);
      const occupied = [], ctx = this.ctx;
      const font = 14 + 2.7 * Math.log2(Math.max(1, this.zoom));
      const lineHeight = Math.ceil(font * 1.38);
      this.scene.style.setProperty("--star-type", font + "px");
      this.scene.style.setProperty("--star-line", lineHeight + "px");
      if (ctx) ctx.font = font + "px " + this.fontFamily;
      const stars = [...this.nodes.values()].filter(n => !n.button.hidden);
      const limit = Math.max(3, Math.round(this.w / 145)) + Math.floor(Math.max(0, this.zoom - 1) * 7);
      const right = this.w - 7, bottom = this.h - 56;
      for (const n of prioritized) {
        if (!n) continue;
        const { x, y } = n.screen;
        const important = n === active || n.id === this.hovered;
        n.label.hidden = true;
        if (n.button.hidden || (!important && occupied.length >= limit)) continue;
        const short = n.title.split(/[：:，]/u)[0];
        const text = important ? n.title : short.length > 18 ? short.slice(0, 17) + "…" : short;
        const textWidth = ctx?.measureText(text).width ?? text.length * font;
        const w = Math.min(this.w - 20, textWidth + 16);
        const h = 6 + lineHeight * Math.max(1, Math.ceil((textWidth + 14) / (this.w - 20)));
        if (y < 5 || y > this.h - 5 || x < 1 || x > this.w - 1) continue;
        const slots = [[x + 11, y - h / 2], [x - w - 11, y - h / 2], [x - w / 2, y + 11], [x - w / 2, y - h - 11]];
        let match = slots.find(([l,t]) => l >= 7 && t >= 51 && l + w <= right && t + h <= bottom &&
          occupied.every(r => l > r.r + 6 || l + w < r.l - 6 || t > r.b + 4 || t + h < r.t - 4) &&
          stars.every(s => s === n || s.screen.x < l - 5 || s.screen.x > l + w + 5 || s.screen.y < t - 5 || s.screen.y > t + h + 5));
        if (!match && important) match = [clamp(x + 11, 7, right - w), clamp(y + 10, 5, bottom - h)];
        if (!match) continue;
        const [l,t] = match;
        n.label.textContent = text;
        n.label.style.left = (16 + l - x) + "px";
        n.label.style.top = (16 + t - y) + "px";
        n.label.style.maxWidth = (this.w - 20) + "px";
        n.label.hidden = false;
        n.button.style.zIndex = important ? (n === active ? 180 : 170) : 115 + Math.round(n.screen.z * 2);
        occupied.push({ l, t, r: l + w, b: t + h });
      }
    }
    bind() {
      const scene = this.scene, signal = this.events.signal;
      const on = (name, fn, options = {}) => scene.addEventListener(name, fn, { ...options, signal });
      const local = e => { const r = scene.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; };
      const star = e => e.target.closest(".torus-star")?.dataset.node;
      const hit = e => {
        if (e.target.closest(".star-label")) return star(e);
        const p = local(e);
        let id, best = e.pointerType === "touch" ? 23 : 16;
        for (const n of this.nodes.values()) {
          if (!n.screen || n.button.hidden) continue;
          const distance = Math.hypot(p.x - n.screen.x, p.y - n.screen.y);
          if (distance < best) { best = distance; id = n.id; }
        }
        return id;
      };
      const hover = id => { if (this.hovered !== id) { this.hovered = id; this.invalidate(); } };
      on("pointerover", e => { if (!this.pointers.size && e.pointerType === "mouse") hover(hit(e)); });
      on("pointerleave", () => hover(null));
      on("focusin", e => { if (e.target.matches(":focus-visible")) hover(star(e)); });
      on("focusout", () => hover(null));
      on("click", e => {
        const id = e.detail === 0 ? star(e) : hit(e);
        if (id && (!this.moved || e.detail === 0)) this.onSelect(id);
      });
      on("wheel", e => {
        e.preventDefault();
        const p = local(e), unit = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? this.h : 1;
        this.zoomBy(Math.exp(-clamp(e.deltaY * unit, -220, 220) * 0.0025), p.x, p.y);
      }, { passive: false });
      on("contextmenu", e => e.preventDefault());
      on("pointerdown", e => {
        if (e.button > 2) return;
        const p = local(e);
        if (!this.pointers.size) { this.moved = false; this.start = p; }
        this.pointers.set(e.pointerId, p);
        if (this.pointers.size > 1) this.moved = true;
        (e.target.closest(".torus-star") || scene).setPointerCapture(e.pointerId);
      });
      on("pointermove", e => {
        const before = this.pointers.get(e.pointerId);
        if (!before) {
          if (e.pointerType === "mouse") hover(hit(e));
          return;
        }
        const now = local(e);
        const other = [...this.pointers].find(([id]) => id !== e.pointerId)?.[1];
        if (!this.moved && Math.hypot(now.x - this.start.x, now.y - this.start.y) < 4) return;
        this.moved = true; hover(null);
        this.pointers.set(e.pointerId, now);
        scene.classList.add("is-dragging");
        const dx = now.x - before.x, dy = now.y - before.y;
        if (other) {
          const was = Math.hypot(before.x - other.x, before.y - other.y), span = Math.hypot(now.x - other.x, now.y - other.y);
          if (was > 2 && span > 2) this.zoomBy(span / was, (before.x + other.x) / 2, (before.y + other.y) / 2);
          this.pan.x += dx / 2; this.pan.y += dy / 2;
        } else if (e.shiftKey || (e.buttons & 6)) {
          this.pan.x += dx; this.pan.y += dy;
        } else {
          this.yaw -= dx * 0.007; this.pitch = clamp(this.pitch + dy * 0.007, -1.56, 1.56);
        }
        this.invalidate();
      });
      const finish = e => {
        this.pointers.delete(e.pointerId);
        if (!this.pointers.size) scene.classList.remove("is-dragging");
      };
      on("pointerup", finish); on("pointercancel", finish); on("lostpointercapture", finish);
      on("keydown", e => {
        const next = { ArrowUp: [0, 0.12], ArrowDown: [0, -0.12], ArrowLeft: [-0.14, 0], ArrowRight: [0.14, 0] }[e.key];
        if (next) { this.yaw += next[0]; this.pitch = clamp(this.pitch + next[1], -1.56, 1.56); }
        else if (e.key === "+" || e.key === "=") this.zoomBy(1.28);
        else if (e.key === "-") this.zoomBy(1 / 1.28);
        else if (e.key === "Home") this.fit();
        else return;
        e.preventDefault();
        this.invalidate();
      });
    }
  }
  window.TopoAtlasTorus = TorusGraph;
})();
