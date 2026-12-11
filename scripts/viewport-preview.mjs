import fs from "node:fs";
import path from "node:path";
import { ROOT } from "./lib.mjs";

// A visible browser fixture: the actual site renders inside a real narrow iframe.
// This checks CSS layout widths; it does not emulate a mobile operating system.
const output = path.join(ROOT, "dist/viewport-preview.html");
if (!fs.existsSync(path.join(ROOT, "dist/index.html")))
  throw Error("Run npm run build first.");
fs.writeFileSync(
  output,
  `<!doctype html>
<html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>TopoAtlas 窄屏检查</title>
<style>body{margin:0;background:#e5ebe6;color:#213c32;font:14px system-ui,sans-serif}header{height:62px;display:flex;align-items:center;justify-content:center;gap:16px}select{padding:7px;border:1px solid #9eb4a6;border-radius:6px}main{padding:0 24px 24px;overflow:auto}iframe{display:block;width:390px;height:780px;margin:0 auto;border:1px solid #a3b6aa;border-radius:14px;background:white;box-shadow:0 5px 24px #263c3020}p{text-align:center;margin:0 0 16px;color:#5f7669}</style>
</head><body><header><strong>实际页面 · 窗口宽度检查</strong><label>页面宽度 <select id="width" aria-label="页面宽度"><option value="390">390 px</option><option value="768">768 px</option><option value="1024">1024 px</option></select></label></header><main><p>仅检查响应式布局；不模拟移动设备系统或触摸输入。</p><iframe title="TopoAtlas 实际运行页面" src="index.html"></iframe></main><script>document.getElementById('width').addEventListener('change',event=>{document.querySelector('iframe').style.width=event.target.value+'px';});</script></body></html>`,
);
console.log(
  "Created dist/viewport-preview.html. Open it through the local preview server.",
);
