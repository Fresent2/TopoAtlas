#!/usr/bin/env python3
"""Independent finite checks for the displayed nine-vertex complex.

This is a reproducible ordinary calculation, not a Lean proof certificate.
It reads the actual facet list from the Lean source. The universal cochain
identities and quotient theorems are checked separately by Lean itself.
"""
from pathlib import Path
from collections import defaultdict, deque
from itertools import combinations
from datetime import datetime, timezone
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'lean/TopoAtlas/Cohomology/TorusCupExample.lean'
text = SOURCE.read_text(encoding='utf-8')
match = re.search(r'def facets\b[\s\S]*?:=\s*!\[([\s\S]*?)\]', text)
if not match:
    raise SystemExit('Could not read the explicit Lean facet list.')
faces = [tuple(map(int, m)) for m in re.findall(r'\((\d+),\s*(\d+),\s*(\d+)\)', match.group(1))]
vertices = sorted(set(v for face in faces for v in face))
edges = sorted(set(edge for face in faces for edge in combinations(face, 2)))
edge_index = {edge: i for i, edge in enumerate(edges)}
vertex_index = {v: i for i, v in enumerate(vertices)}
assert len(faces) == len(set(faces)) == 18
assert all(tuple(sorted(set(face))) == face for face in faces)
assert len(vertices) == 9 and len(edges) == 27

def rank_mod_two(columns):
    basis = {}
    for column in columns:
        value = column
        while value:
            pivot = value.bit_length() - 1
            if pivot in basis:
                value ^= basis[pivot]
            else:
                basis[pivot] = value
                break
    return len(basis)

boundary1 = [(1 << vertex_index[i]) | (1 << vertex_index[j]) for i, j in edges]
boundary2 = []
incidences = defaultdict(list)
for face_number, face in enumerate(faces):
    column = 0
    for omitted in range(3):
        edge = face[:omitted] + face[omitted + 1:]
        column ^= 1 << edge_index[edge]
        incidences[edge].append((face_number, (-1) ** omitted))
    boundary2.append(column)
    image = 0
    for i, column1 in enumerate(boundary1):
        if (column >> i) & 1:
            image ^= column1
    assert image == 0, 'Boundary squared must vanish.'
assert all(len(items) == 2 for items in incidences.values())

# Solve integer orientation compatibility across every common edge.
orientations = {0: 1}
queue = deque([0])
adjacency = defaultdict(list)
for values in incidences.values():
    (i, ci), (j, cj) = values
    adjacency[i].append((j, -ci * cj))
    adjacency[j].append((i, -ci * cj))
while queue:
    i = queue.popleft()
    for j, factor in adjacency[i]:
        proposed = orientations[i] * factor
        if j in orientations:
            assert orientations[j] == proposed, 'Conflicting orientation.'
        else:
            orientations[j] = proposed
            queue.append(j)
assert len(orientations) == len(faces), 'The dual graph must be connected.'

links = []
for vertex in vertices:
    link_edges = [tuple(v for v in face if v != vertex) for face in faces if vertex in face]
    neighbors = defaultdict(set)
    for i, j in link_edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    seen, todo = set(), [next(iter(neighbors))]
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(neighbors[node] - seen)
    assert len(seen) == len(neighbors) and all(len(s) == 2 for s in neighbors.values())
    links.append({'vertex': vertex, 'link_vertices': len(neighbors), 'link_edges': len(link_edges), 'is_cycle': True})

alpha = lambda i, j: int(i % 3 != j % 3)
beta = lambda i, j: int(i // 3 != j // 3)
rows = []
for index, (i, j, k) in enumerate(faces):
    assert (alpha(j,k) - alpha(i,k) + alpha(i,j)) % 2 == 0
    assert (beta(j,k) - beta(i,k) + beta(i,j)) % 2 == 0
    rows.append({'index': index, 'vertices': [i,j,k],
                 'alpha_cup_beta': alpha(i,j) * beta(j,k),
                 'beta_cup_alpha': beta(i,j) * alpha(j,k),
                 'alpha_square': alpha(i,j) * alpha(j,k),
                 'beta_square': beta(i,j) * beta(j,k)})
pairings = {key: sum(row[key] for row in rows) % 2
            for key in ['alpha_cup_beta','beta_cup_alpha','alpha_square','beta_square']}
assert pairings == {'alpha_cup_beta': 1, 'beta_cup_alpha': 1, 'alpha_square': 0, 'beta_square': 0}
r1, r2 = rank_mod_two(boundary1), rank_mod_two(boundary2)
report = {
    'checked_at_utc': datetime.now(timezone.utc).isoformat(),
    'method': 'Independent standard-library Python finite incidence and GF(2) calculation; not a machine proof',
    'source': str(SOURCE.relative_to(ROOT)),
    'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    'vertices': vertices, 'edges': edges, 'faces': faces,
    'counts': {'vertices': len(vertices), 'edges': len(edges), 'faces': len(faces), 'euler_characteristic': len(vertices)-len(edges)+len(faces)},
    'boundary_squared_zero': True, 'each_edge_has_two_faces': True,
    'dual_graph_connected': True, 'integer_orientation_consistent': True,
    'face_orientation_signs': [orientations[i] for i in range(len(faces))],
    'vertex_links': links,
    'mod_two_boundary_ranks': [r1,r2],
    'mod_two_betti_numbers': [len(vertices)-r1,len(edges)-r1-r2,len(faces)-r2],
    'cup_evaluations_by_face': rows, 'cup_trace_values': pairings,
    'all_checks_passed': True,
    'scope': 'Verifies this explicit finite model. Does not formally prove its geometric realization is a torus or compare its cohomology with singular cohomology.'
}
destination = ROOT / 'reports/finite-model-independent.json'
destination.parent.mkdir(exist_ok=True)
destination.write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')
print(json.dumps({k: report[k] for k in ['counts','mod_two_boundary_ranks','mod_two_betti_numbers','cup_trace_values','all_checks_passed']}, indent=2))
