"""Cross-check the public Lean release register against actual compiler exports.

Run after lean-audit.py, acceptance.py and lean-clean-verify.py.
"""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re

ROOT = Path(__file__).resolve().parent.parent
REPORTS = ROOT / "reports"


def read(name):
    return json.loads((REPORTS / (name + ".json")).read_bytes())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    audit, last, independent = (read(name) for name in
        ("lean-verification", "lean-last-attempt", "lean-independent-verification"))
    require(audit["status"] == last["status"] == independent["status"] == "verified", "Audit not verified")
    require(audit["finished_at"] == last["finished_at"] == independent["baseline_finished_at"], "Audit dates disagree")
    require(audit["source_sha256"] == independent["source_sha256"], "Source snapshots differ")
    require(independent["project_cache_empty_before_build"] and independent["statements_axioms_dependencies_match"]
            and independent["all_negative_tests_rejected"], "Missing independent evidence")
    for prefix, hashes in [(ROOT / "lean", audit["source_sha256"]), (ROOT, audit["audit_inputs_sha256"])]:
        for key, expected in hashes.items():
            relative = PurePosixPath(key)
            require(not relative.is_absolute() and ".." not in relative.parts and "\\" not in key, "Unsafe key " + key)
            require(sha256((prefix / relative).read_bytes()).hexdigest() == expected, "Hash mismatch " + key)

    catalog = {d["declaration"]: d for d in read("lean-catalog")}
    inventory = {d["declaration"]: d for d in read("lean-selected")}
    environment = read("lean-environment")
    exported = {d["declaration"]: d for d in environment["declarations"]}
    require(set(catalog) == set(inventory) == set(exported), "Declaration sets disagree")
    require(len(catalog) == audit["explicit_declarations"], "Declaration count disagrees")
    fields = ["statement", "axioms", "type_dependencies", "proof_dependencies", "kind", "has_proof_body"]
    knowledge = {f.stem for f in (ROOT / "content/entries").glob("*.md")}
    sources = audit["source_sha256"]
    allowed = set(audit["axiom_whitelist"])
    for name, row in catalog.items():
        require(all(row[k] == exported[name][k] for k in fields), "Compiler record differs: " + name)
        require(all(row[k] == value for k, value in inventory[name].items() if k != "status"),
                "Source inventory differs: " + name)
        require(row["status"] == "verified", "Missing compiled status: " + name)
        require(row["source_sha256"] == sources[row["source"]] and row["line"] > 0, "Source mismatch: " + name)
        require(set(row["axioms"]) <= allowed and row["axiom_whitelist_passed"], "Extra axiom: " + name)
        require(set(row["knowledge_ids"]) <= knowledge, "Unknown knowledge article: " + name)

    # Edges come only from elaborated types and proof terms, including auxiliary compiled constants.
    graph = read("lean-dependencies")
    edges = {(e["source"], e["target"], e["kind"]) for e in graph["edges"]}
    expected_edges = {(d["declaration"], target, kind)
                      for d in [*exported.values(), *environment["supporting_constants"]]
                      for kind in ("type", "proof") for target in d[kind + "_dependencies"]}
    ids = {node["id"] for node in graph["nodes"]}
    require(edges == expected_edges and len(edges) == len(graph["edges"]), "Compiler dependency graph differs")
    require(all(a in ids and b in ids for a, b, _ in edges), "Unknown graph endpoint")
    trails = read("lean-core-trails")
    for trail in trails:
        names = [trail["core_declaration"], *trail.get("additional_declarations", [])]
        for step in trail["steps"]:
            names.extend(step["declarations"])
        require(set(names) <= catalog.keys() and set(trail["knowledge_ids"]) <= knowledge, "Broken trail " + trail["id"])

    # Module reachability is a source check independent of declaration dependency extraction.
    lean = ROOT / "lean"
    modules = {p.relative_to(lean).with_suffix("").as_posix().replace("/", ".") for p in (lean/"TopoAtlas").rglob("*.lean")}
    seen, todo = set(), ["TopoAtlas"]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        module_file = lean.joinpath(*name.split(".")).with_suffix(".lean")
        for item in re.finditer(r"^\s*(?:public\s+)?import\s+(TopoAtlas(?:\.\w+)+)\s*$", module_file.read_text(encoding="utf8"), re.M):
            todo.append(item[1])
    require(modules <= seen, "Project modules outside the default target: " + str(modules - seen))
    docs = {}
    for name in ("LEAN-CORE-STATEMENTS", "LEAN-SCOPE", "LEAN-QUICKSTART"):
        docs[name] = sha256((ROOT/"docs"/(name+".md")).read_bytes()).hexdigest()
    report = dict(status="verified", checked_at=datetime.now(timezone.utc).isoformat(), lean_proof_snapshot=audit["finished_at"],
                  independent_finished_at=independent["finished_at"], explicit_declarations=len(catalog), theorems=audit["theorems"],
                  lean_sources=sum(k.endswith(".lean") for k in sources), compiler_and_package_inputs=len(sources),
                  modules_reachable_from_default_target=len(modules), records_match_compiler_and_inventory=True,
                  dependency_nodes=len(ids), dependency_edges=len(edges), dependency_graph_exactly_matches_environment_exports=True,
                  allowed_axioms=sorted(allowed), all_hashes_and_knowledge_links_match=True, core_and_legacy_trails=len(trails),
                  negative_fixtures_rejected=len(independent["negative_tests"]), documentation_sha256=docs)
    (REPORTS / "lean-release-check.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                                                     encoding="utf8", newline="\n")
    print(f"Verified {len(catalog)} declarations, {len(edges)} compiler edges, {len(modules)} imported project modules.")


if __name__ == "__main__":
    main()
