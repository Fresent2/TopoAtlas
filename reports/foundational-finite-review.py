"""Independent arithmetic review of the exact finite model in COH-017.

Run from any directory with Python 3.11+. Only the Python standard library is used.
This computes finite checks; it does not replace the Lean kernel proof.
"""
from pathlib import Path
from itertools import combinations, product
from collections import defaultdict
import ast
import hashlib
import json
import re
import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean/TopoAtlas/Cohomology/TorusCupExample.lean"
CERTIFICATE = ROOT / "lean/TopoAtlas/Cohomology/TorusCertificates.lean"
ARTICLE = ROOT / "content/entries/COH-017.md"

text = SOURCE.read_text(encoding="utf-8")
facet_text = text.split("def facets :", 1)[1].split("![", 1)[1].split("]", 1)[0]
faces = [tuple(t) for t in ast.literal_eval("[" + facet_text + "]")]
assert len(faces) == len(set(faces)) == 18
edges = sorted({edge for face in faces for edge in combinations(face, 2)})
assert len(edges) == 27
face_index = {face: i for i, face in enumerate(faces)}

# Reconstruct from periodic Euclidean cells, without using the stored face table.
def vertex(x, y):
    return x % 3 + 3 * (y % 3)

grid_faces = []
for x, y in product(range(3), repeat=2):
    grid_faces.extend([
        tuple(sorted((vertex(x, y), vertex(x + 1, y), vertex(x + 1, y + 1)))),
        tuple(sorted((vertex(x, y), vertex(x, y + 1), vertex(x + 1, y + 1)))),
    ])
assert sorted(grid_faces) == faces

def gf2_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row.bit_length() - 1
            if bit in pivots:
                row ^= pivots[bit]
            else:
                pivots[bit] = row
                break
    return len(pivots)

edge_index = {edge: i for i, edge in enumerate(edges)}
face_boundaries = [
    sum(1 << edge_index[e] for e in combinations(face, 2))
    for face in faces
]
edge_boundaries = [(1 << i) ^ (1 << j) for i, j in edges]
rank_d2 = gf2_rank(face_boundaries)
rank_d1 = gf2_rank(edge_boundaries)
assert (rank_d1, rank_d2) == (8, 17)

alpha = {(i, j): int(i % 3 != j % 3) for i, j in edges}
beta = {(i, j): int(i // 3 != j // 3) for i, j in edges}
cup_rows = [
    [alpha[i, j] * beta[j, k], beta[i, j] * alpha[j, k],
     alpha[i, j] * alpha[j, k], beta[i, j] * beta[j, k]]
    for i, j, k in faces
]
displayed_rows = [
    [int(v) for v in row]
    for row in re.findall(
        r"^\|\s*\d+\s*\|\s*([01])\s*\|\s*([01])\s*\|\s*([01])\s*\|\s*([01])\s*\|$",
        ARTICLE.read_text(encoding="utf-8"), re.M
    )
]
assert displayed_rows == cup_rows
assert [sum(row[k] for row in cup_rows) % 2 for k in range(4)] == [1, 1, 0, 0]

# All 1024 cocycles on the actual 27 edges: 256 anchored potentials and four
# independent pairs of periods. The independently computed kernel dimension
# is 27-rank(d2)=10, so these distinct cocycles exhaust it.
seen = set()
for values in product([0, 1], repeat=10):
    potential = (0,) + values[:8]
    x, y = values[8:]
    a = {
        (i, j): potential[i] ^ potential[j] ^ (x & alpha[i, j]) ^ (y & beta[i, j])
        for i, j in edges
    }
    assert all(a[i, j] ^ a[j, k] ^ a[i, k] == 0 for i, j, k in faces)
    seen.add(tuple(a[e] for e in edges))
    X = a[0, 1] ^ a[1, 2] ^ a[0, 2]
    Y = a[0, 3] ^ a[3, 6] ^ a[0, 6]
    assert (X, Y) == (x, y)
    r = {e: a[e] ^ (X & alpha[e]) ^ (Y & beta[e]) for e in edges}
    f = (0, r[0, 1], r[0, 2], r[0, 3], r[0, 4],
         r[0, 1] ^ r[1, 5], r[0, 6], r[0, 1] ^ r[1, 7], r[0, 8])
    assert all(r[i, j] == f[j] ^ f[i] for i, j in edges)
assert len(seen) == 2 ** (len(edges) - rank_d2) == 1024

# Parse the actual Lean dual-tree primitive, then independently recover the tree.
primitive_text = CERTIFICATE.read_text(encoding="utf-8").split("def tracePrimitive", 1)[1].split("/--", 1)[0]
terms = {}
for i, j, expression in re.findall(r"\|\s*(\d+),\s*(\d+)\s*=>\s*([^\n]+)", primitive_text):
    edge = (int(i), int(j))
    terms[edge] = [face_index[tuple(map(int, t))]
                   for t in re.findall(r"b\s+(\d+)\s+(\d+)\s+(\d+)", expression)]
assert len(terms) == 17
incidence = defaultdict(list)
for k, face in enumerate(faces):
    for edge in combinations(face, 2):
        incidence[edge].append(k)
assert all(len(value) == 2 for value in incidence.values())
adjacency = defaultdict(list)
for edge in terms:
    a, b = incidence[edge]
    adjacency[a].append((b, edge))
    adjacency[b].append((a, edge))
parent = {0: None}
order = [0]
for a in order:
    for b, edge in adjacency[a]:
        if b not in parent:
            parent[b] = (a, edge)
            order.append(b)
assert len(order) == 18
subtrees = {i: {i} for i in range(18)}
for child in reversed(order[1:]):
    p, edge = parent[child]
    assert set(terms[edge]) == subtrees[child]
    assert len(terms[edge]) == len(set(terms[edge]))
    subtrees[p] |= subtrees[child]

# Check delta(tracePrimitive(b)) = b - trace(b)*omega on the 18 basis inputs.
# This verifies all coefficients of a linear identity, not just one example.
for t in range(18):
    u = {edge: terms.get(edge, []).count(t) % 2 for edge in edges}
    for k, (i, j, l) in enumerate(faces):
        lhs = u[j, l] ^ u[i, l] ^ u[i, j]
        rhs = int(k == t) ^ int(k == 0)
        assert lhs == rhs

report = {
    "method": "Independent Python finite incidence, exhaustive restricted-cochain enumeration, and coefficient checks",
    "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "certificate_sha256": hashlib.sha256(CERTIFICATE.read_bytes()).hexdigest(),
    "article_sha256": hashlib.sha256(ARTICLE.read_bytes()).hexdigest(),
    "periodic_grid_faces_match": len(faces),
    "boundary_ranks_mod_two": [rank_d1, rank_d2],
    "displayed_cup_values_checked": len(cup_rows) * 4,
    "restricted_cocycles_exhausted": len(seen),
    "tree_normalization_all_edges_passed": True,
    "dual_tree_edges": len(terms),
    "dual_tree_subtree_formulas_match": True,
    "trace_primitive_linear_coefficients_checked": 18 * 18,
    "all_checks_passed": True,
    "scope": (
        "Checks the displayed nine-vertex finite model over F_2. Enumeration "
        "concerns values on the 27 actual edges, not arbitrary off-edge Lean "
        "function values. This is independent computation, not a substitute "
        "for Lean kernel verification or a geometric singular-model comparison."
    ),
}
(ROOT / "reports/foundational-finite-review.json").write_text(
    json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n"
)
print(json.dumps(report, ensure_ascii=False, indent=2))
