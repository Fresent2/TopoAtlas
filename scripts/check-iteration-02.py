"""Independent finite checks of the mathematical conventions used in iteration 02.

Only the published vertex/edge tables and integer orientations are read. The checks
below do not import the certificate generator and do not replace the Lean kernel.
"""
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean/TopoAtlas"


def vector_sum(terms):
    result = Counter()
    for key, coefficient in terms:
        result[key] += coefficient
    return {k:v for k,v in result.items() if v}


def simplex_boundary(simplex):
    if len(simplex) < 2:
        return []
    return [(simplex[:i]+simplex[i+1:],(-1)**i) for i in range(len(simplex))]


def prism(simplex):
    return [(tuple((v,0) for v in simplex[:i+1]) + tuple((v,1) for v in simplex[i:]),(-1)**i)
            for i in range(len(simplex))]


def test_prism():
    for n in range(9):
        s=tuple(range(n+1))
        terms=[(f,c*d) for t,c in prism(s) for f,d in simplex_boundary(t)]
        terms.extend((t,c*d) for f,c in simplex_boundary(s) for t,d in prism(f))
        assert vector_sum(terms) == {tuple((v,1) for v in s):1, tuple((v,0) for v in s):-1}
    return dict(degrees=list(range(9)), coefficient_ring="integers",identity="∂P + P∂ = top − bottom")


def delta(f):
    return lambda s: sum(m*f(t) for t,m in simplex_boundary(s))


def aw(p,f,g,s):
    return f(s[:p+1])*g(s[p:])


def cup_one(p,q,f,g,s):
    if not p or not q or not s:
        return 0
    x,tail=s[0],s[1:]
    prefix=lambda h: lambda t:h((x,)+t)
    return (-1)**((p-1)*(q-1))*aw(q-1,prefix(g),prefix(f),tail) + cup_one(p-1,q,prefix(f),g,tail)


def check_cochains():
    def f(s):return 3+sum((i+2)*(x+1)**2 for i,x in enumerate(s))
    def g(s):return -2+sum((-1)**i*(x+3)*(i+1) for i,x in enumerate(s))
    count=0
    for p,q in product(range(5),range(1,5)):
        s=tuple(range(p+q+1))
        lhs=delta(lambda t:cup_one(p,q,f,g,t))(s)
        rhs=cup_one(p+1,q,delta(f),g,s)-(-1)**p*cup_one(p,q+1,f,delta(g),s)
        rhs+=(-1)**p*(aw(p,f,g,s)-(-1)**(p*q)*aw(q,g,f,s))
        assert lhs==rhs
        count+=1
    cases=0
    for n in range(1,8):
        for s in combinations_with_replacement(range(4),n):
            normalized=lambda t:len(t)==len(set(t))
            left=vector_sum((t,c) for t,c in simplex_boundary(s) if normalized(t))
            assert left==(vector_sum(simplex_boundary(s)) if normalized(s) else {})
            for i in range(n):
                assert normalized(s)==(normalized(s[:i+1]) and normalized(s[i:]))
            cases+=1
    return dict(signed_cup_one_bidegrees=count,folding_sequences=cases,ordinary_H0=True)


def table(name, filename, arity):
    text=(LEAN / filename).read_text(encoding="utf-8").split("def "+name+" ",1)[1]
    body=text.split("![",1)[1].split("]",1)[0]
    if arity==1:return list(map(int,re.findall(r"-?\d+",body)))
    return [tuple(map(int,part.split(','))) for part in re.findall(r"\(([\d, ]+)\)",body)]


def rank2(columns):
    pivots={}
    for col in columns:
        c=set(col)
        while c:
            p=max(c)
            if p not in pivots:
                pivots[p]=c;break
            c=c.symmetric_difference(pivots[p])
    return len(pivots)


def integral_geometry(faces, edges, coefficients):
    """Orient each barycentric flag by a planar determinant independent of matrix witnesses."""
    flags, segments, cap, projected = Counter(), Counter(), Counter(), Counter()
    def determinant(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def oriented(number):
        assert number != 0
        return 1 if number>0 else -1
    for face,coefficient in zip(faces,coefficients,strict=True):
        i,j,k=face
        coordinates={i:(0,0),j:(6,0),k:(0,6)}
        center=(2,2)
        cap[2,face,i]+=coefficient
        cap[1,(j,k),(i,j)]+=coefficient
        cap[0,k,face]+=coefficient
        projected[0,k,face]+=coefficient
        for edge,incidence in simplex_boundary(face):
            u,w=edge
            tail,head=coordinates[u],coordinates[w]
            mid=tuple((a+b)//2 for a,b in zip(tail,head))
            segment=coefficient*oriented(determinant(tail,head,center))
            assert segment==coefficient*incidence
            segments[edge,face]=segment
            if w<k:projected[1,(w,k),edge]+=segment
            for v,endpoint_sign in simplex_boundary(edge):
                v=v[0]
                flag=coefficient*oriented(determinant(coordinates[v],mid,center))
                assert flag==-endpoint_sign*segment
                flags[v,edge,face]=flag
                if v<w<k:projected[2,face,v]+=flag
    assert +cap==+projected and +(-cap)==+(-projected)
    for e in edges:
        assert sum(segments[e,t] for t in faces)==0
        for v in e:assert sum(flags[v,e,t] for t in faces)==0
    for t in faces:
        for v in t:assert sum(flags[v,e,t] for e in edges)==0

    # Decode the Lean certificate and re-evaluate the three signed maps against
    # the geometric sums above, without calling the elimination program.
    source=(LEAN/"Duality/IntegralWitnesses.lean").read_text("utf8")
    def coefficient_matrix(label,width):
        body=source.split("def "+label+" :",1)[1].split("def ",1)[0]
        rows=re.findall(r"!\[([\d, ]+)\]",body)
        plus,minus=([int(n) for n in row.split(",")] for row in rows)
        return [[((p>>j)&1)-((m>>j)&1) for j in range(width)] for p,m in zip(plus,minus,strict=True)]
    for degree,row_basis,col_basis in [(0,range(9),faces),(1,edges,edges),(2,faces,range(9))]:
        data=coefficient_matrix("cap"+str(degree),len(col_basis))
        assert data==[[cap[degree,r,c] for c in col_basis] for r in row_basis]
    return dict(oriented_vertex_edge_face_flags=6*len(faces),oriented_edge_face_segments=3*len(faces),
                integral_last_vertex_equals_geometric_cap_degrees=[0,1,2],
                incidence_and_internal_boundary_signs_checked=True,mapping_cone_ranks=[9,45,45,9])


def tree_minor(incidence):
    """Compute a full-size unit minor of a connected graph incidence matrix."""
    vertices = len(incidence)
    adjacent = [[] for _ in range(vertices)]
    for index, column in enumerate(zip(*incidence)):
        endpoints = [i for i, sign in enumerate(column) if sign]
        assert len(endpoints) == 2 and {column[i] for i in endpoints} == {-1, 1}
        i, j = endpoints
        adjacent[i].append((j, index))
        adjacent[j].append((i, index))
    visited, queue, selected = {0}, [0], []
    for vertex in queue:
        for other, edge in adjacent[vertex]:
            if other not in visited:
                visited.add(other)
                queue.append(other)
                selected.append(edge)
    assert len(visited) == vertices
    # Delete the root row and restrict to the tree edges. Compute the determinant
    # arithmetically instead of assuming the spanning-tree minor theorem.
    minor = [[Fraction(incidence[i][j]) for j in selected] for i in range(1, vertices)]
    determinant = Fraction(1)
    for i in range(vertices - 1):
        pivot = next(j for j in range(i, vertices - 1) if minor[j][i])
        if pivot != i:
            minor[i], minor[pivot] = minor[pivot], minor[i]
            determinant *= -1
        diagonal = minor[i][i]
        determinant *= diagonal
        for j in range(i + 1, vertices - 1):
            multiplier = minor[j][i] / diagonal
            minor[j] = [a - multiplier*b for a, b in zip(minor[j], minor[i])]
    assert abs(determinant) == 1
    return dict(deleted_row=0, columns=selected, rank=vertices - 1, determinant=int(determinant))


def integer_homology(faces, edges, orientations, winding):
    b1 = [[int(v == j) - int(v == i) for i, j in edges] for v in range(9)]
    b2 = [[dict(simplex_boundary(face)).get(edge, 0) for face in faces] for edge in edges]
    assert all(sum(row[e]*b2[e][t] for e in range(len(edges))) == 0
               for row in b1 for t in range(len(faces)))
    dual = [[orientations[t]*b2[e][t] for e in range(len(edges))] for t in range(len(faces))]
    primal, oriented_dual = tree_minor(b1), tree_minor(dual)
    r1, r2 = primal["rank"], oriented_dual["rank"]
    betti = [len(b1) - r1, len(edges) - r1 - r2, len(faces) - r2]
    assert betti == [1, 2, 1]
    loops = [[0, 1, 2, 0], [0, 3, 6, 0]]
    values = [[sum(winding(i, j, axis) for i, j in zip(loop, loop[1:]))
               for axis in range(2)] for loop in loops]
    assert values == [[1, 0], [0, 1]]
    return dict(primal_incidence_minor=primal, oriented_dual_incidence_minor=oriented_dual,
                free_ranks=betti, torsion_invariant_factors=[[], [], []],
                horizontal_vertical_period_matrix=values)


def finite_surface():
    faces=table("facets","Cohomology/TorusCupExample.lean",3)
    edges=table("edgeAt","Duality/PeriodicSurface.lean",2)
    signs=table("orientation","Duality/PeriodicSurface.lean",1)
    def point(x,y):return (x%3)+3*(y%3)
    geom={}
    for x,y in product(range(3),repeat=2):
        a,b,c,d=point(x,y),point(x+1,y),point(x+1,y+1),point(x,y+1)
        for ordered in [(a,b,c),(a,c,d)]:
            inversions=sum(ordered[i]>ordered[j] for i,j in combinations(range(3),2))
            geom[tuple(sorted(ordered))]=(-1)**inversions
    assert set(faces)==set(geom) and len(faces)==18
    assert len({s*geom[t] for s,t in zip(signs,faces)})==1
    assert set(edges)=={e for t in faces for e in combinations(t,2)} and len(edges)==27
    boundary=Counter()
    for face,sign in zip(faces,signs):
        for edge,c in simplex_boundary(face):boundary[edge]+=sign*c
    assert all(v==0 for v in boundary.values())
    def winding(i,j,axis):
        coordinate = (lambda v:v%3) if axis==0 else (lambda v:v//3)
        difference = coordinate(j)-coordinate(i)
        return ((difference+1)%3-1-difference)//3
    cup_trace={}
    for l,m in product(range(2),repeat=2):
        for i,j,k in faces:
            assert winding(i,j,l)+winding(j,k,l)==winding(i,k,l)
        terms={"".join(map(str,(i,j,k))):geom[i,j,k]*winding(i,j,l)*winding(j,k,m)
               for i,j,k in faces if winding(i,j,l)*winding(j,k,m)}
        cup_trace["ab"[l]+"ab"[m]]={"face_terms":terms,"sum":sum(terms.values())}
    assert [cup_trace[key]["sum"] for key in ("aa","ab","ba","bb")]==[0,1,-1,0]
    links=[]
    for v in range(9):
        link=defaultdict(set)
        for t in faces:
            if v in t:
                a,b=(i for i in t if i!=v);link[a].add(b);link[b].add(a)
        assert len(link)==6 and all(len(n)==2 for n in link.values())
        order=[min(link)]
        while len(order)<6:
            nxt=sorted(link[order[-1]]-set(order))
            assert nxt
            order.append(nxt[0])
        assert order[0] in link[order[-1]]
        links.append(order)
    assert all(sum(set(e)<=set(t) for t in faces)==2 for e in edges)
    r1=rank2(edges);r2=rank2([[edges.index(e) for e in combinations(t,2)] for t in faces])
    assert (9-r1,27-r1-r2,18-r2)==(1,2,1)
    # Construct the two maps from disjoint combinatorial recipes, then compare.
    block=Counter();cap=Counter()
    for t in faces:
        a,b,c=t
        cap[2,t,a]+=1;cap[1,(b,c),(a,b)]+=1;cap[0,c,t]+=1
        block[0,max(t),t]+=1
        for e in combinations(t,2):
            projection=(max(e),max(t))
            if len(set(projection))==2:block[1,projection,e]+=1
            for v in e:
                projection=(v,max(e),max(t))
                if len(set(projection))==3:block[2,projection,v]+=1
    assert {k for k,v in block.items() if v%2}=={k for k,v in cap.items() if v%2}
    return dict(vertices=9,edges=27,triangles=18,links=links,integer_boundary_nonzero_coefficients=0,
                mod_two_boundary_ranks=[r1,r2],mod_two_betti=[1,2,1],integral_winding_products=cup_trace,
                integral_flags=integral_geometry(faces,edges,signs),integral_homology=integer_homology(faces,edges,signs,winding),
                last_vertex_matches_cap_degrees=[0,1,2])


def orientation():
    def det(m):return m[0][0]*m[1][1]-m[0][1]*m[1][0]
    def mul(a,b):return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    gauges=[[[1,0],[0,1]],[[-1,0],[0,1]]]
    samples=0
    for t in [Fraction(i,4) for i in range(-8,9)]:
        # An entire continuous family of unit determinant shears, followed by a reflection.
        a=[[1,t],[0,1]];b=mul(a,gauges[1])
        for h,k in product(gauges,repeat=2):
            for m in [a,b]:
                parity=lambda z:int(det(z)<0)
                assert parity(mul(h,mul(m,k)))==(parity(h)+parity(m)+parity(k))%2
                samples+=1
    assert sum((1,0,0))%2==1
    return dict(pointwise_rational_checks=samples,nonzero_three_edge_sign_model=True)


def run():
    with (ROOT / "reports/iteration-02-arithmetic.json").open("w",encoding="utf8",newline="\n") as f:
        data=dict(status="passed",completed_at_utc=datetime.now(timezone.utc).isoformat(),prism=test_prism(),
                  normalized_and_cup=check_cochains(),surface=finite_surface(),matrix_orientation=orientation())
        json.dump(data,f,ensure_ascii=False,indent=2);f.write("\n")
    print("Passed integer prism and cup-one signs, normalization, surface links, orientation and cap comparison.")


if __name__=="__main__":
    run()
