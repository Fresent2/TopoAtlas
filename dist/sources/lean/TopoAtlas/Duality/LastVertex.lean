import TopoAtlas.Duality.GridCap

/-! Last-vertex simplicial projection on the actual barycentric flags of the periodic grid.
Repeated projected vertices represent zero in normalized chains. -/
namespace TopoAtlas.GridCap
open Witnesses TopoAtlas.PeriodicSurface TopoAtlas.Cohomology.TorusExample
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- Among flags v < e < t in the block of a vertex, only [v₀,01,012] projects to a full
two-simplex. The inequalities below compare last vertices after applying the projection. -/
theorem surviving_flag (v : Fin 9) (e : Fin 27) (t : Fin 18) :
    (v ∈ ends e ∧ e ∈ sides t ∧ v < (edgeAt e).2 ∧ (edgeAt e).2 < (facets t).2.2) ↔
    (v = (facets t).1 ∧ edgeAt e = ((facets t).1,(facets t).2.1)) := by
  revert v e t
  decide

/-- Each projected flag contributes to its original triangle; count all the flags with
initial vertex v rather than entering a cap coefficient by definition. -/
def lastBlock2 : Matrix (Fin 18) (Fin 9) (ZMod 2) := fun t v =>
  ∑ e : Fin 27, if v ∈ ends e ∧ e ∈ sides t ∧ v < (edgeAt e).2 ∧
    (edgeAt e).2 < (facets t).2.2 then 1 else 0

/-- The block of an edge a has the two segments [bₐ,bₜ]. Project their endpoints
to the largest original vertices of a and t and discard a repeated endpoint. -/
def lastBlock1 : Matrix (Fin 27) (Fin 27) (ZMod 2) := fun e a =>
  ∑ t : Fin 18, if a ∈ sides t ∧ (edgeAt a).2 < (facets t).2.2 ∧
    edgeAt e = ((edgeAt a).2,(facets t).2.2) then 1 else 0

def lastBlock0 : Matrix (Fin 9) (Fin 18) (ZMod 2) :=
  fun v t => if v = (facets t).2.2 then 1 else 0

/-- In all three degrees, last-vertex projection of the geometric dual block is exactly
front-face evaluation and back-face retention on the sum of the eighteen faces. -/
theorem last_vertex_dual_is_cap : lastBlock2 = cap2 ∧ lastBlock1 = cap1 ∧ lastBlock0 = cap0 := by
  decide

end TopoAtlas.GridCap
