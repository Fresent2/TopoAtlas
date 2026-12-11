import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { ROOT } from "./lib.mjs";

// Pass explicit filenames so Windows cmd and Node 20 need no glob expansion.
const files = fs
  .readdirSync(path.join(ROOT, "tests"))
  .filter((name) => name.endsWith(".test.mjs"))
  .sort()
  .map((name) => path.join(ROOT, "tests", name));
if (!files.length) throw Error("No project tests were found.");
const result = spawnSync(
  process.execPath,
  ["--test", ...process.argv.slice(2), ...files],
  {
    cwd: ROOT,
    stdio: "inherit",
  },
);
if (result.error) console.error(result.error.message);
process.exit(result.status ?? 1);
