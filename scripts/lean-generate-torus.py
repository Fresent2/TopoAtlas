#!/usr/bin/env python3
"""Regenerate explicit F₂ cohomology certificates.

This code is an untrusted certificate producer. Its generated Lean equations
are universally quantified in the input cochains and are kernel checked.
No external rank calculation is accepted as a theorem.
"""
from pathlib import Path
import json,sys
# Machine reports and redirected console output use UTF-8 on every platform.
for stream in (sys.stdout,sys.stderr):
 if hasattr(stream,'reconfigure'):stream.reconfigure(encoding='utf-8')
ROOT=Path(__file__).resolve().parents[1]
facets=[(0,1,4),(0,1,6),(0,2,3),(0,2,8),(0,3,4),(0,6,8),
        (1,2,5),(1,2,7),(1,4,5),(1,6,7),(2,3,5),(2,7,8),
        (3,4,7),(3,5,6),(3,6,7),(4,5,8),(4,7,8),(5,6,8)]
edges=sorted({tuple(sorted(e)) for i,j,k in facets for e in [(i,j),(i,k),(j,k)]})
eidx={e:i for i,e in enumerate(edges)}
def mask(es):
    out=0
    for e in es:out ^= 1<<eidx[e]
    return out
d1=[mask([(i,j),(i,k),(j,k)]) for i,j,k in facets]
basis={}
for t,row in enumerate(d1):
    witness=1<<t
    while row:
        p=(row&-row).bit_length()-1
        if p not in basis:
            basis[p]=(row,witness);break
        old,w=basis[p];row^=old;witness^=w
def solve(row):
    witness=0
    while row:
        p=(row&-row).bit_length()-1
        if p not in basis:raise ValueError('not in triangle row space')
        old,w=basis[p];row^=old;witness^=w
    return [i for i in range(18) if witness>>i&1]
x=mask([(0,1),(1,2),(0,2)])
y=mask([(0,3),(3,6),(0,6)])
res=[(1<<e)^(x if i%3!=j%3 else 0)^(y if i//3!=j//3 else 0) for e,(i,j) in enumerate(edges)]
paths=[[],[(0,1)],[(0,2)],[(0,3)],[(0,4)],[(0,1),(1,5)],[(0,6)],[(0,1),(1,7)],[(0,8)]]
p=[]
for path in paths:
    v=0
    for e in path:v^=res[eidx[e]]
    p.append(v)
witnesses=[solve(res[e]^p[i]^p[j]) for e,(i,j) in enumerate(edges)]
incidence={e:[t for t,f in enumerate(facets) if set(e)<=set(f)] for e in edges}
assert all(len(ts)==2 for ts in incidence.values())
parent={0:None};parent_edge={};queue=[0]
for t in queue:
    for e in edges:
        ts=incidence[e]
        if t not in ts:continue
        u=ts[1] if ts[0]==t else ts[0]
        if u not in parent:parent[u]=t;parent_edge[u]=e;queue.append(u)
assert len(parent)==18
subtree={t:{t} for t in parent}
for t in reversed(queue[1:]):subtree[parent[t]]|=subtree[t]
dual_sums={parent_edge[t]:sorted(subtree[t]) for t in parent if t}
cert={'vertices':9,'edges':edges,'facets':facets,'triangle_rank_untrusted':len(basis),
      'h1_tree_paths':paths,'h1_triangle_witnesses':witnesses,
      'h2_dual_tree_subtrees':[{ 'edge':list(e),'faces':ts} for e,ts in sorted(dual_sums.items())],
      'trust_note':'All generated identities must be checked by Lean; this JSON is not proof evidence.'}
(ROOT/'reports/lean-torus-certificates.json').write_text(json.dumps(cert,indent=2)+'\n', encoding='utf-8', newline='\n')
header='''import TopoAtlas.Cohomology.TorusCupExample
import TopoAtlas.Cohomology.CupBilinearity
import Mathlib.Tactic.LinearCombination

/-!
# Explicit cohomology coordinates of the nine-vertex complex

The spanning-tree and dual-tree formulas are generated from the displayed
finite complex. Python only supplies coefficients: every identity below is
proved for arbitrary cochains by Lean's kernel. No rank oracle, native code
decision tactic, or assertion of geometric homeomorphism is used.
-/

namespace TopoAtlas.Cohomology.TorusExample

open LowDegree
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The twenty-seven actual increasing edges of the complex. -/
def edgeList : Fin 27 → Fin 9 × Fin 9 :=
  ![EDGES]

/-- The edge list agrees exactly with the face-generated support. -/
theorem edge_iff_mem (i j : Fin 9) : edge i j ↔ ∃ t : Fin 27, edgeList t = (i,j) := by
  unfold edge triangle
  revert i j
  decide

/-- Evaluation on the horizontal three-edge cycle. -/
def coordinateX (a : C1 (Fin 9) (ZMod 2)) : ZMod 2 := a 0 1 + a 1 2 - a 0 2

/-- Evaluation on the vertical three-edge cycle. -/
def coordinateY (a : C1 (Fin 9) (ZMod 2)) : ZMod 2 := a 0 3 + a 3 6 - a 0 6

/-- The canonical cocycle with the prescribed horizontal and vertical periods. -/
def basisCycle (x y : ZMod 2) : Cycle1 (R := ZMod 2) complex :=
  addCycle1 complex (smulCycle1 complex x alpha) (smulCycle1 complex y beta)

/-- Remove both periods from an arbitrary one-cochain. -/
def residual (a : C1 (Fin 9) (ZMod 2)) : C1 (Fin 9) (ZMod 2) :=
  fun i j => a i j - (basisCycle (coordinateX a) (coordinateY a)).val i j

/-- Integrate the period-free cochain along an explicit spanning tree. -/
def normalizingPrimitive (a : C1 (Fin 9) (ZMod 2)) : C0 (Fin 9) (ZMod 2) :=
  ![0,residual a 0 1,residual a 0 2,residual a 0 3,residual a 0 4,
    residual a 0 1 + residual a 1 5,residual a 0 6,
    residual a 0 1 + residual a 1 7,residual a 0 8]

/-- The explicit spanning-tree gauge removes every residual edge value. -/
theorem normalization_on_edges (a : Cycle1 (R := ZMod 2) complex) (t : Fin 27) :
    residual a.val (edgeList t).1 (edgeList t).2 =
      delta0 (normalizingPrimitive a.val) (edgeList t).1 (edgeList t).2 := by
HYPOTHESES
  dsimp [delta1] at HNAMES
  have h2char : (2 : ZMod 2) = 0 := by decide
  have h4char : (4 : ZMod 2) = 0 := by decide
  fin_cases t
CASES

end TopoAtlas.Cohomology.TorusExample
'''
header=header.replace('EDGES',','.join(f'({i},{j})' for i,j in edges))
header=header.replace('HYPOTHESES','\n'.join(f'  have h{t} := a.property {i} {j} {k} (show complex.triangle {i} {j} {k} from ⟨{t}, rfl⟩)' for t,(i,j,k) in enumerate(facets)))
header=header.replace('HNAMES',' '.join(f'h{i}' for i in range(18)))
cases=[]
xtext='(a.val 0 1 + a.val 1 2 - a.val 0 2)'
ytext='(a.val 0 3 + a.val 3 6 - a.val 0 6)'
def rexpr(i,j):
    return f'(a.val {i} {j} - ({xtext} * {int(i%3!=j%3)} + {ytext} * {int(i//3!=j//3)}))'
def pexpr(i):
    return '('+' + '.join(rexpr(*e) for e in paths[i])+')' if paths[i] else '0'
def intvec(es):
    v=[0]*27
    for e,c in es:v[eidx[e]]+=c
    return v
xi=intvec([((0,1),1),((1,2),1),((0,2),-1)])
yi=intvec([((0,3),1),((3,6),1),((0,6),-1)])
ri=[[int(e==q)-int(i%3!=j%3)*xi[q]-int(i//3!=j//3)*yi[q] for q in range(27)] for e,(i,j) in enumerate(edges)]
pi=[[sum(ri[eidx[e]][q] for e in path) for q in range(27)] for path in paths]
d1i=[intvec([((i,j),1),((i,k),-1),((j,k),1)]) for i,j,k in facets]
for idx,((i,j),w) in enumerate(zip(edges,witnesses)):
    cases.append(f'  · change {rexpr(i,j)} = {pexpr(j)} - {pexpr(i)}')
    expr=' + '.join(f'h{i}' for i in w)
    if expr:
        coeff=[ri[idx][q]-pi[j][q]+pi[i][q]-sum(d1i[t][q] for t in w) for q in range(27)]
        nums=sorted({abs(c) for c in coeff if c})
        assert all(n in [2,4] for n in nums)
        norm='ring' if not nums else '(ring_nf; simp ['+', '.join(f'h{n}char' for n in nums)+'])'
        cases.append('    linear_combination (norm := '+norm+') '+expr)
    else:
        cases.append('    ring')
header=header.replace('CASES','\n'.join(cases))
def bface(t):
    i,j,k=facets[t]
    return f'b {i} {j} {k}'
def ps(e):
    return '('+' + '.join(bface(t) for t in dual_sums[e])+')' if e in dual_sums else '0'
extra="""
/-- A cochain supported on a single face, with total trace one. -/
def fundamentalDual : Cycle2 (R := ZMod 2) complex :=
  ⟨fun i j k => if (i,j,k) = (0,1,4) then 1 else 0, by
    intro i j k l h
    exact False.elim h⟩

/-- Sum cochain values on subtrees of the explicit dual spanning tree. -/
def tracePrimitive (b : C2 (Fin 9) (ZMod 2)) : C1 (Fin 9) (ZMod 2) :=
  fun i j => match i.val, j.val with
"""
for e,ts in sorted(dual_sums.items()):
    extra+=f'  | {e[0]}, {e[1]} => '+ ' + '.join(bface(t) for t in ts)+'\n'
extra+='  | _, _ => 0\n'
extra+="""
/-- The dual-tree primitive reduces any two-cochain to its total trace. -/
theorem trace_normalization_on_faces (b : C2 (Fin 9) (ZMod 2)) (t : Fin 18) :
    b (facets t).1 (facets t).2.1 (facets t).2.2 -
      trace b * fundamentalDual.val (facets t).1 (facets t).2.1 (facets t).2.2 =
    delta1 (tracePrimitive b) (facets t).1 (facets t).2.1 (facets t).2.2 := by
  have h2char : (2 : ZMod 2) = 0 := by decide
  fin_cases t
"""
for t,(i,j,k) in enumerate(facets):
    extra+=f'  · change b {i} {j} {k} - trace b * {int(t==0)} = {ps((j,k))} - {ps((i,k))} + {ps((i,j))}\n'
    extra+=('    simp [trace, facets, Fin.sum_univ_succ]\n' if t==0 else '    simp only [trace, facets, Fin.sum_univ_succ]\n')
    coeff=[int(q==t)-int(t==0)-int(q in dual_sums.get((j,k),[]))+int(q in dual_sums.get((i,k),[]))-int(q in dual_sums.get((i,j),[])) for q in range(18)]
    if any(coeff):
        assert all(c in [-2,0,2] for c in coeff)
        extra+='    apply sub_eq_zero.mp\n    ring_nf\n    simp [h2char]\n'
    else:extra+='    ring\n' 
header=header.replace('\nend TopoAtlas.Cohomology.TorusExample',extra+'\nend TopoAtlas.Cohomology.TorusExample')
(ROOT/'lean/TopoAtlas/Cohomology/TorusCertificates.lean').write_text(header, encoding='utf-8', newline='\n')
print(f'Generated {len(edges)} edge certificates, {len(dual_sums)} dual-tree entries; all require Lean verification.')
