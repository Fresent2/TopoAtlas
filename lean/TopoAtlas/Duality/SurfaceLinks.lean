import TopoAtlas.Cohomology.TorusCupExample
import Mathlib.Data.Finset.Image

/-! Local surface certificates for the actual eighteen facets. Every link is computed
from all incident triangles, including the closing edge of its six-cycle. -/
namespace TopoAtlas.SurfaceLinks

open TopoAtlas.Cohomology.TorusExample
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Canonical unoriented edge key, with endpoints sorted. -/
def key (a b : Fin 9) : Fin 9 × Fin 9 := (min a b, max a b)

/-- All (unordered) one-faces of the t-th facet, with their actual vertex labels. -/
def faceEdges (t : Fin 18) : Finset (Fin 9 × Fin 9) :=
  let (i,j,k) := facets t
  {key i j, key j k, key i k}

/-- The incidence set is obtained from the facet table; multiplicities are not assumed. -/
def incident (i j : Fin 9) : Finset (Fin 18) :=
  Finset.univ.filter (fun t => key i j ∈ faceEdges t)

/-- Taking opposite edges of incident triangles computes the actual link one-faces. -/
def opposite (v : Fin 9) (t : Fin 18) : Finset (Fin 9 × Fin 9) :=
  let (i,j,k) := facets t
  if v = i then {key j k} else if v = j then {key i k} else if v = k then {key i j} else ∅

/-- Undirected edge set of the link, with all eighteen facets considered. -/
def link (v : Fin 9) : Finset (Fin 9 × Fin 9) :=
  Finset.univ.biUnion (opposite v)

/-- Cyclic orders serve as witnesses. The succeeding theorems check them against the facets. -/
def linkOrder : Fin 9 → Fin 6 → Fin 9 :=
  ![![1,4,3,2,8,6],
    ![0,4,5,2,7,6],
    ![0,3,5,1,7,8],
    ![0,2,5,6,7,4],
    ![0,1,5,8,7,3],
    ![1,2,3,6,8,4],
    ![0,1,7,3,5,8],
    ![1,2,8,4,3,6],
    ![0,2,7,4,5,6]]

/-- Each cyclic order embeds six distinct vertices. -/
theorem linkOrder_injective (v : Fin 9) : Function.Injective (linkOrder v) := by
  have cert : ∀ v : Fin 9, ∀ i j : Fin 6, linkOrder v i = linkOrder v j → i = j := by decide
  exact cert v

/-- The listed cycle avoids its own central vertex. -/
theorem linkOrder_ne_center (v : Fin 9) (i : Fin 6) : linkOrder v i ≠ v := by
  revert v i
  decide

/-- The link is exactly a six-cycle, including its closing edge, with no extra chords. -/
theorem link_eq_hexagon (v : Fin 9) :
    link v = Finset.univ.image (fun i : Fin 6 => key (linkOrder v i) (linkOrder v (i+1))) := by
  revert v
  decide

/-- Every pair is incident to zero or exactly two facets, by direct kernel reduction. -/
theorem incidence_count (i j : Fin 9) : (incident i j).card = 0 ∨ (incident i j).card = 2 := by
  revert i j
  decide

/-- The 1-skeleton in the previous cohomology development is exactly the supported face incidence. -/
theorem edge_iff_incident (i j : Fin 9) :
    edge i j ↔ i < j ∧ (incident i j).Nonempty := by
  unfold edge triangle
  revert i j
  decide

/-- Every original ordered edge has precisely two distinct incident triangles. -/
theorem edge_two_faces {i j : Fin 9} (h : edge i j) : (incident i j).card = 2 := by
  have hn := Finset.card_pos.mpr ((edge_iff_incident i j).mp h).2
  rcases incidence_count i j with h0 | h2
  · omega
  · exact h2

/-- The vertices detected by the link are exactly the neighbors in the original complex. -/
theorem neighbors_eq_link_vertices (v w : Fin 9) :
    (incident v w).Nonempty ↔ ∃ i : Fin 6, linkOrder v i = w := by
  revert v w
  decide

/-- Connectivity, witnessed by paths of at most two actual unoriented edges. -/
theorem connected_in_two (v w : Fin 9) :
    v = w ∨ (incident v w).Nonempty ∨
    ∃ u : Fin 9, (incident v u).Nonempty ∧ (incident u w).Nonempty := by
  revert v w
  decide

/-- No two listed facet indices encode the same ordered triangle. -/
theorem facets_injective : Function.Injective facets := by
  intro i j
  exact (by decide : ∀ i j : Fin 18, facets i = facets j → i = j) i j

end TopoAtlas.SurfaceLinks
