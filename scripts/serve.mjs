import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import { spawn } from "node:child_process";
import { fileURLToPath } from "node:url";

const defaultRoot = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../dist",
);
const types = {
  ".html": "text/html; charset=utf-8",
  ".js": "text/javascript; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".svg": "image/svg+xml",
  ".woff2": "font/woff2",
  ".woff": "font/woff",
  ".ttf": "font/ttf",
  ".md": "text/plain; charset=utf-8",
  ".lean": "text/plain; charset=utf-8",
  ".txt": "text/plain; charset=utf-8",
  ".log": "text/plain; charset=utf-8",
  ".png": "image/png",
  ".jpg": "image/jpeg",
  ".pdf": "application/pdf",
};

export function createStaticServer(directory = defaultRoot) {
  const root = path.resolve(directory);
  return http.createServer((req, res) => {
    try {
      if (!["GET", "HEAD"].includes(req.method)) {
        res.writeHead(405, { Allow: "GET, HEAD" });
        res.end();
        return;
      }
      const requested = decodeURIComponent(
        new URL(req.url, "http://localhost").pathname,
      );
      const target = path.resolve(root, "." + requested);
      if (target !== root && !target.startsWith(root + path.sep)) {
        res.writeHead(403);
        res.end("Forbidden");
        return;
      }
      const file =
        fs.existsSync(target) && fs.statSync(target).isDirectory()
          ? path.join(target, "index.html")
          : target;
      if (!fs.existsSync(file) || !fs.statSync(file).isFile()) {
        res.writeHead(404, { "Content-Type": "text/plain; charset=utf-8" });
        res.end("TopoAtlas: file not found");
        return;
      }
      res.writeHead(200, {
        "Content-Type": types[path.extname(file)] || "application/octet-stream",
        "Content-Length": fs.statSync(file).size,
        "Cache-Control": "no-cache",
        "X-Content-Type-Options": "nosniff",
      });
      if (req.method === "HEAD") {
        res.end();
        return;
      }
      const stream = fs.createReadStream(file);
      stream.on("error", () => res.destroy());
      stream.pipe(res);
    } catch {
      if (!res.headersSent) res.writeHead(400);
      res.end("Bad request");
    }
  });
}

function openBrowser(url) {
  const args =
    process.platform === "win32"
      ? ["cmd", ["/c", "start", "", url]]
      : process.platform === "darwin"
        ? ["open", [url]]
        : ["xdg-open", [url]];
  const child = spawn(args[0], args[1], { stdio: "ignore", detached: true });
  child.on("error", () => console.log(`请手动在浏览器中打开 ${url}`));
  child.unref();
}

if (
  process.argv[1] &&
  path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)
) {
  const argv = process.argv.slice(2),
    pi = argv.indexOf("--port");
  const port = Number(pi >= 0 ? argv[pi + 1] : process.env.PORT || 4173);
  const host =
    process.env.HOST ||
    (process.env.SITES_MANAGED_LINUX_CONTAINER === "1"
      ? "0.0.0.0"
      : "127.0.0.1");
  if (!Number.isInteger(port) || port < 0 || port > 65535) {
    console.error("端口必须是 0–65535 的整数。");
    process.exit(1);
  }
  if (!fs.existsSync(path.join(defaultRoot, "index.html"))) {
    console.error("未找到 dist/index.html。请先运行 npm run build。");
    process.exit(1);
  }
  const server = createStaticServer();
  server.on("error", (error) => {
    console.error(
      error.code === "EADDRINUSE"
        ? `端口 ${port} 已被占用。可运行 npm start -- --port 4180。`
        : `无法启动本地服务：${error.message}`,
    );
    process.exitCode = 1;
  });
  server.listen(port, host, () => {
    const actualPort = server.address().port;
    const url = `http://127.0.0.1:${actualPort}/`;
    console.log(`TopoAtlas ready: ${url}`);
    console.log("按 Ctrl+C 停止。正文、检索、笔记和代码均在本地使用。");
    if (argv.includes("--open")) openBrowser(url);
  });
  for (const sig of ["SIGTERM", "SIGINT"])
    process.on(sig, () => server.close(() => process.exit(0)));
}
