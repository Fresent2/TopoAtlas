import fs from "node:fs";
import path from "node:path";
import { ROOT, loadEntries, validateCatalog, renderMarkdown } from "./lib.mjs";
const partial = process.argv.includes("--partial"),
  entries = loadEntries();
const report = validateCatalog(entries, { partial });
const titles = new Map(entries.map((e) => [e.id, e.title]));
report.mathErrors = [];
report.formulas = 0;
for (const e of entries) {
  const p = path.join(ROOT, "content/entries", `${e.id}.md`);
  if (!fs.existsSync(p)) continue;
  const r = renderMarkdown(fs.readFileSync(p, "utf8"), { id: e.id, titles });
  report.mathErrors.push(...r.mathErrors);
  report.formulas += r.mathFormulas.length;
}
report.valid = report.valid && report.mathErrors.length === 0;
const { graph, ...summary } = report;
summary.checked_at_utc = new Date().toISOString();
summary.partial = partial;
fs.mkdirSync(path.join(ROOT, "reports"), { recursive: true });
fs.writeFileSync(
  path.join(ROOT, "reports/content-validation.json"),
  JSON.stringify(summary, null, 2),
);
console.log(
  `Knowledge: ${entries.length} entries, ${report.formulas} formulas, ${report.errors.length} schema/link/graph errors, ${report.mathErrors.length} math errors, ${report.warnings.length} warnings.`,
);
for (const e of report.errors.slice(0, 30)) console.error(e);
for (const e of report.mathErrors.slice(0, 20))
  console.error(`${e.entry}: ${e.error}`);
if (!report.valid) process.exitCode = 1;
