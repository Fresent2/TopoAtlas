"""Construct an integral contraction of the mapping cone of the signed cap map.

All entries come from the 3-by-3 periodic triangulation. Row and column operations
use integer unit pivots. The independently compiled Lean file checks the original
incidences, cap matrices, both chain maps and both homotopies over the integers.
"""
from itertools import combinations, product
from pathlib import Path
import argparse


def zeros(m, n):
    return [[0]*n for _ in range(m)]


def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def trans(a):
    return [list(x) for x in zip(*a)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def add(a, b):
    return [[x+y for x,y in zip(r,s,strict=True)] for r,s in zip(a,b,strict=True)]


def mul(a, b):
    columns = trans(b)
    return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in columns] for row in a]


def block(tl, tr, bl, br):
    return [x+y for x,y in zip(tl,tr,strict=True)] + [x+y for x,y in zip(bl,br,strict=True)]


def preimage_solver(a):
    """Find P with A P A = A by reducing U A V to a rectangular identity block."""
    m,n = len(a),len(a[0])
    work = [row.copy() for row in a]
    u,v = identity(m),identity(n)
    rank = 0
    for k in range(min(m,n)):
        pivot = next(((i,j) for i in range(k,m) for j in range(k,n) if abs(work[i][j])==1),None)
        if pivot is None:
            if any(work[i][j] for i in range(k,m) for j in range(k,n)):
                raise ValueError("Remaining cone matrix has no unit pivot")
            break
        i,j=pivot
        for matrix in (work,u):
            matrix[k],matrix[i] = matrix[i],matrix[k]
        for matrix in (work,v):
            for row in matrix: row[k],row[j]=row[j],row[k]
        if work[k][k]==-1:
            for matrix in (work,u): matrix[k] = [-v for v in matrix[k]]
        for i in range(m):
            if i!=k and (factor:=work[i][k]):
                for matrix in (work,u):
                    matrix[i] = [x-factor*y for x,y in zip(matrix[i],matrix[k])]
        for j in range(n):
            if j!=k and (factor:=work[k][j]):
                for matrix in (work,v):
                    for row in matrix: row[j] -= factor*row[k]
        rank+=1
    p=mul([row[:rank] for row in v],u[:rank])
    assert mul(a,mul(p,a)) == a
    return p


def certificate():
    def vertex(x,y): return x%3 + 3*(y%3)
    signs = {}
    for x,y in product(range(3),repeat=2):
        i,j,k,l = vertex(x,y),vertex(x+1,y),vertex(x+1,y+1),vertex(x,y+1)
        for t in [(i,j,k),(i,k,l)]:
            signs[tuple(sorted(t))]=(-1)**sum(a>b for a,b in combinations(t,2))
    faces=sorted(signs)
    edges=sorted({edge for face in faces for edge in combinations(face,2)})
    edge_id={edge:i for i,edge in enumerate(edges)}
    bd1=[[int(v==j)-int(v==i) for i,j in edges] for v in range(9)]
    bd2=[[int(e==(j,k))-int(e==(i,k))+int(e==(i,j)) for i,j,k in faces] for e in edges]
    cap0=[[signs[t]*int(v==t[2]) for t in faces] for v in range(9)]
    cap1=zeros(27,27)
    for i,j,k in faces: cap1[edge_id[j,k]][edge_id[i,j]]+=signs[i,j,k]
    cap2=[[signs[t]*int(v==t[0]) for v in range(9)] for t in faces]
    # Front evaluation gives d D^p = (-1)^(p+1) D^(p+1) delta on a cycle.
    # Domain homological degrees 0,1,2 are cohomological degrees 2,1,0.
    a=[None,trans(bd2),scale(-1,trans(bd1))]
    b=[None,bd1,bd2]
    f=[cap0,cap1,cap2]
    for k in (1,2):assert mul(b[k],f[k])==mul(f[k-1],a[k])
    cone=[None,block(bd1,cap0,[],[]),
          block(bd2,cap1,zeros(18,18),scale(-1,a[1])),
          cap2+scale(-1,a[2])]
    # Choose an integral preimage of each residual column of id-hd. Check dh+hd
    # on every basis vector, including the top degree where no fillers remain.
    h=[]
    for k in range(3):
        dim=len(cone[k+1])
        residual=identity(dim) if k==0 else add(identity(dim),scale(-1,mul(h[k-1],cone[k])))
        h.append(mul(preimage_solver(cone[k+1]),residual))
        assert mul(cone[k+1],h[k])==residual
    assert mul(h[2],cone[3])==identity(9)
    dims_b=(9,27,18,0)
    g=[[row[:dims_b[k]] for row in h[k][dims_b[k+1]:]] for k in range(3)]
    s=[[row[dims_b[k+1]:] for row in h[k+1][dims_b[k+2]:]] for k in range(2)]
    t=[scale(-1,[row[:dims_b[k]] for row in h[k][:dims_b[k+1]]]) for k in range(2)]
    for k in (1,2):assert mul(a[k],g[k])==mul(g[k-1],b[k])
    for d,p,q,hom in [(a,g,f,s),(b,f,g,t)]:
        for k in range(3):
            actual=mul(p[k],q[k])
            statement=identity(len(actual))
            if k>0:statement=add(statement,mul(hom[k-1],d[k]))
            if k<2:statement=add(statement,mul(d[k+1],hom[k]))
            assert actual==statement
    return dict(bd1=bd1,bd2=bd2,cap0=cap0,cap1=cap1,cap2=cap2,
                inverse0=g[0],inverse1=g[1],inverse2=g[2],
                sourceH0=s[0],sourceH1=s[1],targetH0=t[0],targetH1=t[1])


def lean_source():
    lines=["import Mathlib.Data.Fin.VecNotation","import Mathlib.Data.Matrix.Basic","",
           "/-! Integer witnesses from unit-pivot contraction of the cap mapping cone.",
           "Generated by scripts/integer-cap-certificates.py; checked in IntegralCap.lean. -/",
           "namespace TopoAtlas.IntegralCap.Witnesses","",
           "def signedRows {m n : ℕ} (positive negative : Fin m → ℕ) : Matrix (Fin m) (Fin n) ℤ :=",
           "  fun i j => if (positive i).testBit j.val then 1 else if (negative i).testBit j.val then -1 else 0",""]
    for name,rows in certificate().items():
        assert all(abs(x)<=1 for row in rows for x in row)
        def masks(sign):return "!["+", ".join(str(sum(1<<j for j,x in enumerate(row) if x==sign)) for row in rows)+"]"
        lines += [f"def {name} : Matrix (Fin {len(rows)}) (Fin {len(rows[0])}) ℤ :=",
                  "  signedRows "+masks(1)+"\n    "+masks(-1),""]
    return "\n".join(lines+["end TopoAtlas.IntegralCap.Witnesses",""])


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    options=cli.parse_args()
    path=Path(__file__).resolve().parents[1]/"lean/TopoAtlas/Duality/IntegralWitnesses.lean"
    data=lean_source().encode()
    if options.check:
        if path.read_bytes()!=data:raise SystemExit("Integral witness source differs.")
    else:path.write_bytes(data)
    print("Verified the signed integral cap matrices, cone contraction and both chain homotopies.")
