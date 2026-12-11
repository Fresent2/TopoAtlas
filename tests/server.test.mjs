import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import http from "node:http";
import { once } from "node:events";
import { createStaticServer } from "../scripts/serve.mjs";

function request(port, route, method = "GET") {
  return new Promise((resolve, reject) => {
    const req = http.request(
      { host: "127.0.0.1", port, path: route, method },
      (res) => {
        let text = "";
        res.setEncoding("utf8");
        res.on("data", (chunk) => (text += chunk));
        res.on("end", () =>
          resolve({ status: res.statusCode, headers: res.headers, text }),
        );
      },
    );
    req.on("error", reject);
    req.end();
  });
}
test("Local server delivers HTML, handles HEAD, and confines requests to its document root", async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "topoatlas-server-test-"));
  const root = path.join(dir, "dist");
  fs.mkdirSync(root);
  fs.writeFileSync(
    path.join(root, "index.html"),
    "<!doctype html><title>TopoAtlas</title>",
  );
  fs.writeFileSync(path.join(dir, "private.txt"), "outside document root");
  const server = createStaticServer(root);
  server.listen(0, "127.0.0.1");
  await once(server, "listening");
  const port = server.address().port;
  try {
    const home = await request(port, "/");
    assert.equal(home.status, 200);
    assert.match(home.text, /TopoAtlas/);
    assert.match(home.headers["content-type"], /^text\/html/);
    assert.equal((await request(port, "/", "HEAD")).text, "");
    assert.equal((await request(port, "/missing.html")).status, 404);
    assert.equal((await request(port, "/%2e%2e%2fprivate.txt")).status, 403);
    assert.equal((await request(port, "/%ZZ")).status, 400);
    assert.equal((await request(port, "/", "POST")).status, 405);
  } finally {
    server.close();
    await once(server, "close");
    fs.rmSync(dir, { recursive: true });
  }
});
