"""Exercise the static release gate on independently extracted data.

Run: python scripts/test-release-gate.py --archive /path/to/TopoAtlas.zip --report regression.json
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
gate = ROOT / "scripts/check-release.mjs"
archive_tools = runpy.run_path(str(ROOT / "scripts/verify-package.py"))
stamp = lambda: datetime.now(timezone.utc).isoformat()


def claim_faculty_approval(data):
    rows = json.loads(data)
    rows[0]["faculty_accepted"] = True
    return json.dumps(rows, ensure_ascii=False).encode()


def broken_anchor(data):
    original = b'href="#article-'
    if original not in data:
        raise ValueError("Fixture needs an article anchor")
    return data.replace(original, b'href="#missing-article-', 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    node = shutil.which("node")
    if not node:
        raise ValueError("Install the supported Node.js runtime first")
    report = {
        "started_at_utc": stamp(), "status": "running", "platform": sys.platform,
        "node": subprocess.check_output([node, "--version"], text=True).strip(),
        "archive": args.archive.name, "archive_sha256": sha256(args.archive.read_bytes()).hexdigest(),
        "script_sha256": sha256(gate.read_bytes()).hexdigest(), "fixtures": [],
    }
    try:
        with tempfile.TemporaryDirectory(prefix="TopoAtlas 门禁 ") as work:
            project, _ = archive_tools["extract"](args.archive, Path(work))
            manifest = archive_tools["verify_manifest"](project)
            tested_gate = project / "scripts/check-release.mjs"
            report["archived_gate_sha256"] = manifest["scripts/check-release.mjs"]
            # This also supports validating a revised gate against an earlier candidate.
            tested_gate.write_bytes(gate.read_bytes())

            def check():
                proc = subprocess.run([node, str(tested_gate)], cwd=project, capture_output=True, timeout=180)
                return proc.returncode, json.loads((project / "reports/static-release-validation.json").read_bytes())

            code, status = check()
            if code or status["errors"]:
                raise ValueError("Clean candidate failed the current gate: " + str(status["errors"][:2]))
            report["initial_gate"] = status["status"]
            report["content_hash"] = status["build"]["contentHash"]
            append_byte = lambda contents: contents + b"\n"
            fixtures = [
                ("renderer-bytes", "dist/assets/torus-webgl.js", append_byte, "BYTE_MISMATCH"),
                ("signed-lean-download", "dist/sources/lean/TopoAtlas/Duality/IntegralCap.lean", append_byte, "BYTE_MISMATCH"),
                ("article-download", "dist/sources/DUA-023.md", append_byte, "BYTE_MISMATCH"),
                ("faculty-claim", "reports/acceptance-catalog.json", claim_faculty_approval, "UNSUPPORTED_ACCEPTANCE"),
                ("public-register-copy", "dist/evidence/acceptance-summary.json", append_byte, "BYTE_MISMATCH"),
                ("volume-fragment", "dist/volumes/duality.html", broken_anchor, "MISSING_FRAGMENT"),
                ("missing-figure", "dist/figures/iteration-02/dua-023.svg", None, "FILE_UNREADABLE"),
            ]
            for name, relative, change, expected in fixtures:
                file = project / relative
                original = file.read_bytes()
                try:
                    if change is None:
                        file.unlink()
                    else:
                        file.write_bytes(change(original))
                    code, status = check()
                finally:
                    file.write_bytes(original)
                codes = sorted({error["code"] for error in status["errors"]})
                if code != 1 or expected not in codes:
                    raise ValueError(f"Fixture {name}: exit {code}, actual {codes}, expected {expected}")
                report["fixtures"].append({"case": name, "file": relative, "exit_code": code,
                                            "detected_codes": codes, "expected_code": expected})
                print(name, expected, flush=True)
            code, status = check()
            if code or status["errors"]:
                raise ValueError("Restored copy did not return to the passing state")
            report["restored_gate"] = status["status"]
            report["status"] = "passed"
    except Exception as error:
        report["status"], report["error"] = "failed", str(error)
        raise
    finally:
        report["finished_at_utc"] = stamp()
        args.report.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf8", newline="\n")


if __name__ == "__main__":
    main()
