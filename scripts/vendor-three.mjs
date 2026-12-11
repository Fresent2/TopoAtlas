/** Rebuild the browser-only subset using the pinned npm packages in a separate directory. */
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

const toolsDirectory = process.argv[2];
if (!toolsDirectory) throw new Error("Pass the directory containing three@0.180.0 and esbuild@0.25.10.");
const packages = path.join(path.resolve(toolsDirectory), "node_modules");
const require = createRequire(path.join(packages, "..", "package.json"));
const esbuild = require("esbuild");
const three = JSON.parse(fs.readFileSync(path.join(packages, "three/package.json"), "utf8"));
if (three.version !== "0.180.0" || esbuild.version !== "0.25.10") throw new Error("The pinned vendor versions are required.");
const names = ["WebGLRenderer","Scene","Group","PerspectiveCamera","BufferGeometry","Float32BufferAttribute",
  "ShaderMaterial","Mesh","LineSegments","Points","DoubleSide","AdditiveBlending","Vector2"];
const result = await esbuild.build({
  stdin: { contents: "export { " + names.join(", ") + " } from 'three';", resolveDir: path.dirname(packages), loader: "js" },
  platform: "browser", format: "iife", globalName: "TopoAtlasThree", target: "es2020",
  bundle: true, minify: true, legalComments: "inline", write: false, charset: "utf8"
});
const target = fileURLToPath(new URL("../vendor/three/", import.meta.url));
const bundle = path.join(target, "three.min.js");
if (process.argv.includes("--check")) {
  if (!Buffer.from(result.outputFiles[0].contents).equals(fs.readFileSync(bundle))) throw new Error("Three.js bundle differs.");
} else {
  fs.mkdirSync(target, {recursive:true});
  fs.writeFileSync(bundle, result.outputFiles[0].contents);
  fs.copyFileSync(path.join(packages, "three/LICENSE"), path.join(target,"LICENSE"));
}
console.log("three@" + three.version + " · " + result.outputFiles[0].contents.length + " bytes");
