#!/usr/bin/env python3
"""Package a self-contained TopoAtlas snapshot, without dependency caches.

Run a candidate rehearsal:
  python3 scripts/pack-release.py --candidate --output /tmp/TopoAtlas-candidate.zip

Run the release only after all checks and the requested work period:
  python3 scripts/pack-release.py --output /absolute/path/TopoAtlas-Iteration-02.zip

The ZIP contains one TopoAtlas/ directory and a SHA256SUMS.txt manifest.
The archive's own SHA-256 and packaging receipt are external, never self-hashed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys
import time
import zipfile
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent.parent
ROOT_FILES = {
    ".gitattributes", ".gitignore", "README.md", "LICENSE", "THIRD-PARTY-NOTICES.md", "CONTENT-CONTRACT.md",
    "NEXT-ITERATION-PROMPT.md", "START.html", "start.cmd", "start.sh", "verify-lean.cmd", "package.json",
}
ROOT_DIRECTORIES = {"content", "dist", "docs", "lean", "public", "reports", "scripts", "src", "tests", "vendor"}
EXCLUDED_COMPONENTS = {".lake", ".git", "node_modules", "__pycache__", ".build-stage", ".dist-previous"}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip", ".olean", ".ilean"}
EXCLUDED_FILES = {".DS_Store", "Thumbs.db", "viewport-preview.html"}


def stamp() -> str:
    return datetime.now(timezone.utc).isoformat()


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_json(relative: str):
    return json.loads((ROOT / relative).read_text(encoding="utf-8"))


def included_paths() -> list[Path]:
    files = []
    for name in sorted(ROOT_FILES):
        file = ROOT / name
        if not file.is_file() or file.is_symlink():
            raise ValueError(f"Required regular root file is missing: {name}")
        files.append(file)
    for name in sorted(ROOT_DIRECTORIES):
        directory = ROOT / name
        if not directory.is_dir() or directory.is_symlink():
            raise ValueError(f"Required regular directory is missing: {name}")
        for current, dirs, names in os.walk(directory, followlinks=False):
            dirs[:] = sorted(d for d in dirs if d not in EXCLUDED_COMPONENTS)
            for child in dirs:
                if (Path(current) / child).is_symlink():
                    raise ValueError(f"Unexpected symlink: {Path(current) / child}")
            for child in sorted(names):
                file = Path(current) / child
                if child in EXCLUDED_FILES or file.suffix in EXCLUDED_SUFFIXES or child.endswith("-working.log"):
                    continue
                if file.is_symlink() or not file.is_file():
                    raise ValueError(f"Expected a regular file: {file}")
                relative = file.relative_to(ROOT).as_posix()
                if any(char in relative for char in "\r\n\\"):
                    raise ValueError(f"Manifest-unsafe filename: {relative!r}")
                files.append(file)
    return sorted(files, key=lambda p: p.relative_to(ROOT).as_posix())


def verify_release_state(candidate: bool) -> dict:
    node = shutil.which("node")
    if not node:
        raise ValueError("Node.js is required to verify the release before packaging")
    gate_run = subprocess.run([node, str(ROOT / "scripts/check-release.mjs")], cwd=ROOT,
                              capture_output=True, text=True, encoding="utf-8", errors="replace")
    if gate_run.returncode:
        raise ValueError("Current static release gate rejected packaging: " + (gate_run.stderr or gate_run.stdout)[-4000:])
    build = read_json("reports/build-report.json")
    gate = read_json("reports/static-release-validation.json")
    audit = read_json("reports/lean-verification.json")
    last = read_json("reports/lean-last-attempt.json")
    if build.get("partial") or not build.get("valid") or not build.get("evidenceValid"):
        raise ValueError("A strict, successful website build is required")
    if gate.get("status") not in {"passed", "verified"} or gate.get("errors"):
        raise ValueError("Run scripts/check-release.mjs successfully before packaging")
    for key in ("generatedAt", "contentHash", "version"):
        if gate.get("build", {}).get(key) != build.get(key):
            raise ValueError(f"Static gate is not for this build: {key}")
    if audit.get("status") != "verified" or last.get("status") != "verified":
        raise ValueError("The most recent Lean audit must be verified")
    for file, expected in audit.get("source_sha256", {}).items():
        actual = ROOT / "lean" / file
        if not actual.is_file() or digest(actual.read_bytes()) != expected:
            raise ValueError(f"Lean source is stale: {file}")
    work = read_json("reports/work-session.json")
    start = datetime.fromisoformat(work["started_at_utc"].replace("Z", "+00:00"))
    elapsed = (datetime.now(timezone.utc) - start).total_seconds()
    minimum = work.get("requested_duration_minutes", 180) * 60
    if not candidate:
        release = read_json("reports/RELEASE.json")
        independent = read_json("reports/lean-independent-verification.json")
        if (last.get("finished_at") != audit["finished_at"] or independent.get("status") != "verified"
                or independent.get("baseline_finished_at") != audit["finished_at"]
                or independent.get("source_sha256") != audit["source_sha256"]
                or not independent.get("project_cache_empty_before_build")
                or not independent.get("statements_axioms_dependencies_match")
                or not independent.get("all_negative_tests_rejected")):
            raise ValueError("The final archive requires an independent rebuild of this exact Lean audit")
        for relative, expected in audit["audit_inputs_sha256"].items():
            if digest((ROOT / relative).read_bytes()) != expected:
                raise ValueError(f"Final audit input differs: {relative}")
        if elapsed < minimum:
            raise ValueError(f"Minimum work period not reached: {elapsed / 60:.2f} / {minimum / 60:g} minutes")
        if work.get("status") != "completed" or release.get("status") != "released":
            raise ValueError("Final work-session and RELEASE records must be completed before release packaging")
        finish = datetime.fromisoformat(work["finished_at_utc"].replace("Z", "+00:00"))
        recorded = (finish - start).total_seconds()
        if recorded < minimum or finish > datetime.now(timezone.utc):
            raise ValueError("Invalid recorded completion time")
        if abs(work.get("elapsed_seconds", -1) - recorded) > 1:
            raise ValueError("Recorded elapsed duration disagrees with timestamps")
        if release.get("contentHash") != build.get("contentHash"):
            raise ValueError("Release record must refer to the current content hash")
    # This is the only report deliberately exempted from the gate's own copied
    # evidence equality check: it is generated after the website build.
    shutil.copyfile(ROOT / "reports/static-release-validation.json", ROOT / "dist/evidence/static-release-validation.json")
    return {"build": build, "work": work, "elapsed_seconds_at_pack": round(elapsed, 3)}


def verify_archive(archive: Path, expected: dict[str, bytes]) -> dict:
    with zipfile.ZipFile(archive, "r") as zipped:
        bad = zipped.testzip()
        if bad:
            raise ValueError(f"ZIP CRC failure: {bad}")
        names = zipped.namelist()
        if len(names) != len(set(names)):
            raise ValueError("Duplicate ZIP members")
        expected_names = {"TopoAtlas/" + name for name in expected}
        if set(names) != expected_names:
            raise ValueError("ZIP member set differs from snapshot")
        for name in names:
            parts = PurePosixPath(name).parts
            if not parts or parts[0] != "TopoAtlas" or ".." in parts or PurePosixPath(name).is_absolute():
                raise ValueError(f"Unsafe ZIP member: {name}")
            if any(component in EXCLUDED_COMPONENTS for component in parts):
                raise ValueError(f"Excluded cache in archive: {name}")
            if zipped.read(name) != expected[name.removeprefix("TopoAtlas/")]:
                raise ValueError(f"Archive bytes differ: {name}")
        if not zipped.getinfo("TopoAtlas/start.sh").external_attr >> 16 & 0o100:
            raise ValueError("POSIX launcher lost its executable mode")
    return {"crc_passed": True, "snapshot_bytes_match": True, "no_duplicate_members": True,
            "no_excluded_cache": True, "posix_launcher_executable": True}


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--candidate", action="store_true", help="Allow a rehearsal before the final minimum work duration")
    parser.add_argument("--replace", action="store_true", help="Replace this task's existing archive at the exact output path")
    args = parser.parse_args()
    output = args.output.expanduser().resolve()
    if output == ROOT or ROOT in output.parents:
        raise ValueError("Write the archive outside the project to prevent recursive packaging")
    if output.suffix.lower() != ".zip":
        raise ValueError("Output must end in .zip")
    if output.exists() and not args.replace:
        raise FileExistsError(f"Output already exists; use --replace if intentional: {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    state = verify_release_state(args.candidate)
    files = included_paths()
    snapshot = {file.relative_to(ROOT).as_posix(): file.read_bytes() for file in files}
    checksums = "".join(f"{digest(data)}  {name}\n" for name, data in snapshot.items())
    manifest = checksums.encode("utf-8")
    (ROOT / "SHA256SUMS.txt").write_bytes(manifest)
    snapshot["SHA256SUMS.txt"] = manifest
    temp = output.with_name(output.name + ".building")
    try:
        with zipfile.ZipFile(temp, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9, strict_timestamps=False) as zipped:
            for name, data in sorted(snapshot.items()):
                info = zipfile.ZipInfo("TopoAtlas/" + name, date_time=time.gmtime()[0:6])
                info.create_system = 3
                info.external_attr = (0o100755 if name == "start.sh" else 0o100644) << 16
                info.compress_type = zipfile.ZIP_DEFLATED
                zipped.writestr(info, data)
        checks = verify_archive(temp, snapshot)
        changed = [name for name, data in snapshot.items() if (ROOT / name).read_bytes() != data]
        if changed:
            raise ValueError(f"Project changed while packaging: {changed}")
        os.replace(temp, output)
    finally:
        if temp.exists():
            temp.unlink()
    archive_sha = digest(output.read_bytes())
    checksum_path = output.with_suffix(".sha256")
    checksum_path.write_text(f"{archive_sha}  {output.name}\n", encoding="utf-8", newline="\n")
    receipt = {
        "status": "candidate" if args.candidate else "released",
        "packaged_at_utc": stamp(), "archive": output.name,
        "sha256": archive_sha, "archive_bytes": output.stat().st_size,
        "uncompressed_bytes": sum(len(data) for data in snapshot.values()),
        "file_count": len(snapshot), "manifested_file_count": len(snapshot) - 1,
        "single_root": "TopoAtlas", "content_hash": state["build"]["contentHash"],
        "elapsed_seconds_at_pack": state["elapsed_seconds_at_pack"],
        "checks": checks,
        "note": "CRC and byte verification are performed by this packer. Independent extraction/build evidence is recorded separately.",
    }
    receipt_path = output.with_suffix(".package.json")
    receipt_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, FileNotFoundError, FileExistsError, KeyError, OSError) as error:
        print(f"Packaging stopped: {error}", file=sys.stderr)
        raise SystemExit(1)
