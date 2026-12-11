"""Generate the mathematical acceptance register from the verified Lean environment."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def read(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def write(path, data):
    (ROOT / path).write_bytes((json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode())


def generate():
    audit = read("reports/lean-verification.json")
    attempt = read("reports/lean-last-attempt.json")
    if (attempt["status"] != "verified" or attempt["finished_at"] != audit["finished_at"]
            or any(attempt[k] != 0 or audit[k] != 0 for k in ("build_exit_code", "audit_exit_code"))):
        raise ValueError("The most recent build and audit must match the verified snapshot")
    for path, digest in audit["audit_inputs_sha256"].items():
        if sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Audit input has changed: {path}")
    catalog = read("reports/lean-catalog.json")
    graph = read("reports/lean-dependencies.json")
    if audit["status"] != "verified" or audit["explicit_declarations"] != len(catalog):
        raise ValueError("A successful current audit is required")
    for path, digest in audit["source_sha256"].items():
        if sha256((ROOT / "lean" / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Audited source has changed: {path}")
    entries = {e["id"]: e for path in (ROOT / "content/catalog").glob("*.json")
               for e in json.loads(path.read_text(encoding="utf-8"))}
    by_name = {(Path(d["source"]).stem, d["declaration"].split(".")[-1]): d for d in catalog}
    plan = read("content/acceptance-plan.json")
    trails = read("reports/lean-core-trails.json")
    core_trails = [t for t in trails if t["title"].startswith(("T1", "T2", "T3", "T4", "T5"))]
    core_names = {t["core_declaration"]: t["id"] for t in core_trails}
    register = []
    used = set()
    for i, item in enumerate(plan["verified"] + plan["open"], 1):
        page = entries[item["knowledge_id"]]
        row = dict(candidate_id=f"TA-{i:03}", title=item["title"], knowledge_id=page["id"],
                   knowledge_title=page["title"], module=page["module"],
                   prerequisites=page["prerequisites"], sources=page["sources"],
                   faculty_accepted=None, in_candidate_register=True)
        if "obstacle" in item:
            row.update(status="open", core=False, obstacle=item["obstacle"], target_statement=item["target_statement"],
                       scope=item["assumptions"], statements=[],
                       axioms=None, compilation=None, origin=None)
        else:
            ds = [by_name[item["source"], short] for short in item["declarations"]]
            for d in ds:
                if d["status"] != "verified" or not d["axiom_whitelist_passed"]:
                    raise ValueError(f"Unverified candidate {d['declaration']}")
                if d["declaration"] in used:
                    raise ValueError(f"Duplicate declaration across mathematical candidates: {d['declaration']}")
                used.add(d["declaration"])
            statements = [{key:d[key] for key in ("declaration","kind","statement","source","line","source_sha256",
                           "coverage","assumptions","origin","origin_note","axioms","has_proof_body")} for d in ds]
            trails_for_item = [core_names[d["declaration"]] for d in ds if d["declaration"] in core_names]
            row.update(status="verified", core=bool(trails_for_item), core_trails=trails_for_item,
                       statements=statements, scope=ds[0]["assumptions"],
                       origin=sorted({d["origin"] for d in ds}), axioms=sorted({a for d in ds for a in d["axioms"]}),
                       compilation=dict(status="verified", build_exit_code=audit["build_exit_code"],
                                        audit_exit_code=audit["audit_exit_code"],lean_version=audit["lean_version"],
                                        mathlib_commit=audit["mathlib_commit"],finished_at=audit["finished_at"]))
        register.append(row)
    # Types and proof terms are different edges. Recursively follow project-owned constants,
    # including compiler-generated helpers. Stop at library boundaries and keep their names.
    local = {n["id"] for n in graph["nodes"] if not n["external"]}
    neighbors = {k:defaultdict(set) for k in ("proof","type")}
    for edge in graph["edges"]:
        neighbors[edge["kind"]][edge["source"]].add(edge["target"])
    closures = []
    for guide in core_trails:
        name = guide["core_declaration"]
        if name not in local:raise ValueError(f"Core guide lacks current environment evidence: {name}")
        result = {"guide":guide["id"],"declaration":name}
        for label, kinds in (("proof_only", ("proof",)), ("type_and_proof", ("type","proof"))):
            visited = set()
            leaves = set()
            todo = [name]
            while todo:
                dep = todo.pop()
                if dep in visited:continue
                visited.add(dep)
                for kind in kinds:
                    for target in neighbors[kind].get(dep, ()):
                        if target in local:todo.append(target)
                        else:leaves.add(target)
            result[label] = dict(project=sorted(visited-{name}), external_leaves=sorted(leaves))
        closures.append(result)
    n = len(register)
    verified = sum(row["status"]=="verified" for row in register)
    summary = dict(selection=plan["selection"], knowledge_entries=len(entries), explicit_lean_declarations=len(catalog),
                   lean_theorems=audit["theorems"], lean_definitions=audit["definitions"],
                   lean_structures=audit["structures"], lean_inductives=audit.get("inductives",0),
                   candidates=n, strictly_verified_candidates=verified, open_candidates=n-verified,
                   verified_fraction=dict(numerator=verified,denominator=n),
                   prop_theorem_candidates=sum(any(s["kind"]=="theorem" for s in r["statements"]) for r in register),
                   checked_construction_only_candidates=sum(r["status"]=="verified" and not any(
                       s["kind"]=="theorem" for s in r["statements"]) for r in register),
                   faculty_acceptances_recorded=0, faculty_result="未提供学院签署记录",
                   cumulative_proof_size=None, cumulative_proof_size_status="学院统计口径待确认",
                   core_guides=len(core_trails), audit_finished_at=audit["finished_at"],
                   lean_version=audit["lean_version"], mathlib_commit=audit["mathlib_commit"],
                   project_authored_declarations=audit["project_authored_declarations"],
                   mathlib_reuse_bridges=audit["mathlib_reuse_bridges"],
                   audit_source="reports/lean-verification.json", proof_dependency_method=graph["method"])
    write("reports/acceptance-catalog.json", register)
    write("reports/acceptance-summary.json",summary)
    write("reports/core-dependency-closures.json",closures)
    print(f"{verified}/{n} candidates verified, {len(closures)} audited project dependency closures.")


if __name__=="__main__":
    generate()
