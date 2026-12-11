#!/usr/bin/env python3
"""Independently extract a TopoAtlas ZIP, verify its manifest and rebuild it.

Python 3.11+ and Node.js 20.11+ are needed, but Lean is not executed by this
script. Project source hashes are checked against the delivered Lean evidence.
The target directory must be new or empty; existing work is never replaced.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time
import zipfile

ROOT = Path(__file__).resolve().parent.parent


def now():
    return datetime.now(timezone.utc).isoformat()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def extract(archive, destination):
    if destination.exists() and any(destination.iterdir()):
        raise ValueError("The extraction destination must be new or empty")
    destination.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(archive) as zipped:
        members = zipped.infolist()
        names = [member.filename for member in members]
        if len({name.casefold() for name in names}) != len(names):
            raise ValueError("Duplicate or case-colliding archive paths")
        if sum(member.file_size for member in members) > 512 * 1024 * 1024:
            raise ValueError("Unexpectedly large archive; this verifier is for the compact source release")
        for member in members:
            name = PurePosixPath(member.filename)
            if name.is_absolute() or not name.parts or name.parts[0] != "TopoAtlas" or ".." in name.parts:
                raise ValueError(f"Unsafe member path: {member.filename}")
            if any(c in member.filename for c in "\\\r\n:"):
                raise ValueError(f"Nonportable member path: {member.filename}")
            if (member.external_attr >> 16) & 0o170000 == 0o120000:
                raise ValueError(f"Archive contains a symbolic link: {member.filename}")
            if {".lake", ".git", "node_modules", "__pycache__"}.intersection(name.parts):
                raise ValueError(f"Unexpected cache: {member.filename}")
            if member.is_dir():
                continue
            target = destination.joinpath(*name.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(zipped.read(member))
            if member.filename == "TopoAtlas/start.sh":
                target.chmod(0o755)
        bad = zipped.testzip()
        if bad:
            raise ValueError(f"ZIP CRC failed: {bad}")
    return destination / "TopoAtlas", len(members)


def verify_manifest(project):
    manifest = project / "SHA256SUMS.txt"
    entries = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        expected, relative = line.split("  ", 1)
        if not re.fullmatch(r"[0-9a-f]{64}", expected):
            raise ValueError("Malformed manifest checksum")
        path = PurePosixPath(relative)
        if path.is_absolute() or ".." in path.parts or relative in entries:
            raise ValueError(f"Unsafe or duplicate manifest member: {relative}")
        actual = project.joinpath(*path.parts)
        if not actual.is_file() or sha(actual.read_bytes()) != expected:
            raise ValueError(f"File differs from manifest: {relative}")
        entries[relative] = expected
    found = {p.relative_to(project).as_posix() for p in project.rglob("*") if p.is_file()}
    if found != set(entries) | {"SHA256SUMS.txt"}:
        raise ValueError("Manifest does not cover exactly the extracted file set")
    return entries


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--report", type=Path, default=ROOT / "reports/package-rehearsal.json")
    parser.add_argument("--verify-only", action="store_true", help="Check the exact final ZIP without repeating the rebuild rehearsal")
    args = parser.parse_args()
    archive, destination, report_file = args.archive.resolve(), args.destination.resolve(), args.report.resolve()
    report_file.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    report = {"started_at_utc": now(), "archive": archive.name, "archive_sha256": sha(archive.read_bytes()),
              "status": "running", "runtime_platform": sys.platform, "python_version": sys.version.split()[0],
              "destination_label": destination.name, "commands": [], "browser_executed": False,
              "lean_compiler_executed": False,
              "scope": "manifest-only" if args.verify_only else "independent-extraction-and-website-rebuild"}

    def save():
        report_file.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")

    def run(label, command, cwd, timeout=180):
        tick = time.monotonic()
        result = subprocess.run(command, cwd=cwd, capture_output=True, text=True,
                                encoding="utf-8", errors="replace", timeout=timeout)
        log = report_file.with_name(report_file.stem + "-" + label + ".log")
        log.write_text(result.stdout + ("\nSTDERR:\n" + result.stderr if result.stderr else ""),
                       encoding="utf-8", newline="\n")
        report["commands"].append({"label": label, "argv": [Path(command[0]).name, *command[1:]],
                                   "exit_code": result.returncode, "duration_seconds": round(time.monotonic() - tick, 3),
                                   "log": log.name})
        save()
        if result.returncode:
            raise ValueError(f"{label} failed; see {log.name}")
        return result.stdout

    try:
        project, count = extract(archive, destination)
        manifest = verify_manifest(project)
        report.update({"archive_members": count, "manifested_files": len(manifest), "manifest_valid": True,
                       "no_dependency_cache": not (project / "lean/.lake").exists(),
                       "extraction_path_contains_cjk": bool(re.search(r"[\u3400-\u9fff]", str(destination))),
                       "extraction_path_contains_space": " " in str(destination)})
        delivered = json.loads((project / "reports/build-report.json").read_text(encoding="utf-8"))
        report["delivered_content_hash"] = delivered["contentHash"]
        report["tested_source_hashes"] = {key: value for key, value in manifest.items()
                                           if key.startswith(("src/", "scripts/", "tests/", "content/", "lean/", "vendor/"))}
        if not args.verify_only:
            node = shutil.which("node")
            if not node:
                raise ValueError("Node.js is required for the independent rebuild")
            report["node_version"] = run("node-version", [node, "--version"], project).strip()
            run("validate", [node, "scripts/validate.mjs"], project)
            tap = run("tests", [node, "scripts/test.mjs", "--test-reporter=tap"], project)
            report["unit_tests"] = {key: int(re.search(rf"^# {key} (\d+)$", tap, re.M).group(1))
                                     for key in ("tests", "pass", "fail", "cancelled", "skipped")}
            run("build", [node, "scripts/build.mjs"], project)
            run("static-gate", [node, "scripts/check-release.mjs"], project)
            rebuilt = json.loads((project / "reports/build-report.json").read_text(encoding="utf-8"))
            report["rebuilt_content_hash"] = rebuilt["contentHash"]
            report["content_hash_reproduced"] = rebuilt["contentHash"] == delivered["contentHash"]
            if not report["content_hash_reproduced"] or rebuilt["stats"] != delivered["stats"]:
                raise ValueError("Rebuilt content differs from the delivered catalog")
            # Direct HTTP checks are service tests, not browser UI tests.
            http_code = r'''
import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';
const root=process.argv[1];
const {createStaticServer}=await import(pathToFileURL(path.join(root,'scripts/serve.mjs')));
const server=createStaticServer(path.join(root,'dist'));
await new Promise(resolve=>server.listen(0,'127.0.0.1',resolve));
const paths=['index.html','assets/app.js','assets/core.js','vendor/katex/katex.min.css','data/atlas.js','reading.html','figures/cohomology/nine-vertex-torus.svg','sources/lean/TopoAtlas/Cohomology/TorusCohomology.lean'];
try{
const results=[];
for(const file of paths){
 const response=await fetch('http://127.0.0.1:'+server.address().port+'/'+file);
 const body=Buffer.from(await response.arrayBuffer());
 assert.equal(response.status,200);assert.deepEqual(body,fs.readFileSync(path.join(root,'dist',file)));
 results.push({path:file,status:response.status,bytes:body.length,type:response.headers.get('content-type')});
}
console.log(JSON.stringify({status:'passed',resources:results},null,2));
}finally{await new Promise(resolve=>server.close(resolve));}
'''
            http_stdout = run("http", [node, "--input-type=module", "-e", http_code, str(project)], project)
            report["http"] = json.loads(http_stdout)
            report["static_gate"] = json.loads((project / "reports/static-release-validation.json").read_text(encoding="utf-8"))["checks"]
        report["status"] = "passed"
    except Exception as error:
        report["status"] = "failed"
        report["error"] = str(error)
    finally:
        report["finished_at_utc"] = now()
        report["elapsed_seconds"] = round(time.monotonic() - started, 3)
        save()
    print(json.dumps({key: value for key, value in report.items() if key not in {"tested_source_hashes", "commands", "static_gate"}},ensure_ascii=False,indent=2))
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
