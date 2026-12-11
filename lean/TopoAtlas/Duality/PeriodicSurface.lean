import TopoAtlas.Duality.SurfaceLinks
import TopoAtlas.Duality.FlagDuality

/-! The periodic grid, link tests and barycentric blocks refer to the same facet table. -/
namespace TopoAtlas.PeriodicSurface
open TopoAtlas.Cohomology.TorusExample TopoAtlas.SurfaceLinks Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Coordinates are taken mod 3, with row-major vertex labels. -/
def point (x y : Fin 3) : Fin 9 := ⟨x.val + 3*y.val, by omega⟩

/-- Two increasing vertex sets per grid square, first identifying periodic boundaries. -/
def splitSquare (x y : Fin 3) (upper : Bool) : Finset (Fin 9) :=
  {point x y, if upper then point x (y+1) else point (x+1) y, point (x+1) (y+1)}

def facetVertices (t : Fin 18) : Finset (Fin 9) :=
  let (a,b,c) := facets t
  {a,b,c}

theorem periodic_iff (s : Finset (Fin 9)) :
    (∃ x y : Fin 3, ∃ upper : Bool, splitSquare x y upper = s) ↔
    ∃ t : Fin 18, facetVertices t = s := by
  constructor
  · rintro ⟨x,y,b,rfl⟩
    exact (by decide : ∀ x y : Fin 3, ∀ b, ∃ t, facetVertices t = splitSquare x y b) x y b
  · rintro ⟨t,rfl⟩
    exact (by decide : ∀ t : Fin 18, ∃ x y : Fin 3, ∃ b, splitSquare x y b = facetVertices t) t

/-- Enumeration of precisely the 27 ordered edges. -/
def edgeAt : Fin 27 → Fin 9 × Fin 9 := ![(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,4),(1,5),(1,6),(1,7),(2,3),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,8),(6,7),(6,8),(7,8)]

theorem edgeAt_bijective_on_support (i j : Fin 9) :
    edge i j ↔ ∃! e : Fin 27, edgeAt e = (i,j) := by
  unfold edge triangle ExistsUnique
  revert i j
  decide

def ends (e : Fin 27) : Finset (Fin 9) := {(edgeAt e).1,(edgeAt e).2}

def sides (f : Fin 18) : Finset (Fin 27) := univ.filter (fun e => edgeAt e ∈ faceEdges f)

/-- Each closed-incidence hypothesis used in the flag-boundary construction is checked
against the 18 original facets. Their circle links are certified in SurfaceLinks. -/
def gridSurface : FlagDuality.Surface (Fin 9) (Fin 27) (Fin 18) where
  ends := ends
  sides := sides
  ends_pair := by decide
  sides_three := by decide
  edge_faces := by decide
  corner := by decide
  vertex_flag := by decide

/-- Signed coefficients obtained by orienting each lifted unit square counterclockwise. -/
def orientation : Fin 18 → ℤ := ![1,-1,-1,1,-1,-1,1,-1,-1,1,1,1,1,-1,-1,1,-1,1]

/-- Coefficient of a sorted edge in the boundary of an oriented sorted triangle. -/
def incidenceInt (e : Fin 27) (t : Fin 18) : ℤ :=
  let (i,j,k) := facets t
  (if edgeAt e = (j,k) then 1 else 0) - (if edgeAt e = (i,k) then 1 else 0) +
    (if edgeAt e = (i,j) then 1 else 0)

/-- Every triangle occurs with a unit coefficient and the ordinary integer boundary vanishes. -/
theorem oriented_cycle :
    (∀ t, orientation t = 1 ∨ orientation t = -1) ∧
    (∀ e, ∑ t : Fin 18, orientation t * incidenceInt e t = 0) := by decide

theorem modTwo_fundamental_cycle (e : Fin 27) :
    ∑ f : Fin 18, (if e ∈ sides f then (1 : ZMod 2) else 0) = 0 := by
  revert e
  decide

end TopoAtlas.PeriodicSurface
