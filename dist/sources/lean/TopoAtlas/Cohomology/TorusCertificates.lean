import TopoAtlas.Cohomology.TorusCupExample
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
  ![(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,4),(1,5),(1,6),(1,7),(2,3),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,8),(6,7),(6,8),(7,8)]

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
  have h0 := a.property 0 1 4 (show complex.triangle 0 1 4 from ⟨0, rfl⟩)
  have h1 := a.property 0 1 6 (show complex.triangle 0 1 6 from ⟨1, rfl⟩)
  have h2 := a.property 0 2 3 (show complex.triangle 0 2 3 from ⟨2, rfl⟩)
  have h3 := a.property 0 2 8 (show complex.triangle 0 2 8 from ⟨3, rfl⟩)
  have h4 := a.property 0 3 4 (show complex.triangle 0 3 4 from ⟨4, rfl⟩)
  have h5 := a.property 0 6 8 (show complex.triangle 0 6 8 from ⟨5, rfl⟩)
  have h6 := a.property 1 2 5 (show complex.triangle 1 2 5 from ⟨6, rfl⟩)
  have h7 := a.property 1 2 7 (show complex.triangle 1 2 7 from ⟨7, rfl⟩)
  have h8 := a.property 1 4 5 (show complex.triangle 1 4 5 from ⟨8, rfl⟩)
  have h9 := a.property 1 6 7 (show complex.triangle 1 6 7 from ⟨9, rfl⟩)
  have h10 := a.property 2 3 5 (show complex.triangle 2 3 5 from ⟨10, rfl⟩)
  have h11 := a.property 2 7 8 (show complex.triangle 2 7 8 from ⟨11, rfl⟩)
  have h12 := a.property 3 4 7 (show complex.triangle 3 4 7 from ⟨12, rfl⟩)
  have h13 := a.property 3 5 6 (show complex.triangle 3 5 6 from ⟨13, rfl⟩)
  have h14 := a.property 3 6 7 (show complex.triangle 3 6 7 from ⟨14, rfl⟩)
  have h15 := a.property 4 5 8 (show complex.triangle 4 5 8 from ⟨15, rfl⟩)
  have h16 := a.property 4 7 8 (show complex.triangle 4 7 8 from ⟨16, rfl⟩)
  have h17 := a.property 5 6 8 (show complex.triangle 5 6 8 from ⟨17, rfl⟩)
  dsimp [delta1] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have h2char : (2 : ZMod 2) = 0 := by decide
  have h4char : (4 : ZMod 2) = 0 := by decide
  fin_cases t
  · change (a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0))) - 0
    ring
  · change (a.val 0 2 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) = ((a.val 0 2 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0))) - 0
    ring
  · change (a.val 0 3 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 3 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - 0
    ring
  · change (a.val 0 4 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 4 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - 0
    ring
  · change (a.val 0 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - 0
    ring
  · change (a.val 0 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - 0
    ring
  · change (a.val 1 2 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) = ((a.val 0 2 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0))) - ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)))
    ring
  · change (a.val 1 4 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 4 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)))
    linear_combination (norm := ring) h0
  · change (a.val 1 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)))
    ring
  · change (a.val 1 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)))
    linear_combination (norm := (ring_nf; simp [h2char])) h1
  · change (a.val 1 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)))
    ring
  · change (a.val 2 3 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 3 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 2 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)))
    linear_combination (norm := (ring_nf; simp [h2char])) h2
  · change (a.val 2 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 2 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)))
    linear_combination (norm := ring) h6
  · change (a.val 2 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 2 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)))
    linear_combination (norm := (ring_nf; simp [h2char])) h7
  · change (a.val 2 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 2 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)))
    linear_combination (norm := ring) h3
  · change (a.val 3 4 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) = ((a.val 0 4 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 3 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := ring) h4
  · change (a.val 3 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 3 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := (ring_nf; simp [h2char])) h2 + h6 + h10
  · change (a.val 3 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 3 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    ring
  · change (a.val 3 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 3 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := (ring_nf; simp [h2char])) h1 + h9 + h14
  · change (a.val 4 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 4 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := (ring_nf; simp [h2char])) h0 + h8
  · change (a.val 4 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 4 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := (ring_nf; simp [h2char])) h1 + h4 + h9 + h12 + h14
  · change (a.val 4 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 4 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := (ring_nf; simp [h2char])) h1 + h3 + h4 + h7 + h9 + h11 + h12 + h14 + h16
  · change (a.val 5 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := (ring_nf; simp [h2char, h4char])) h2 + h6 + h10 + h13
  · change (a.val 5 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)) = ((a.val 0 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 5 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := (ring_nf; simp [h2char])) h0 + h1 + h3 + h4 + h7 + h8 + h9 + h11 + h12 + h14 + h15 + h16
  · change (a.val 6 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) = ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := (ring_nf; simp [h2char])) h1 + h9
  · change (a.val 6 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) = ((a.val 0 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 6 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := ring) h5
  · change (a.val 7 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) = ((a.val 0 8 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1))) - ((a.val 0 1 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 1 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 0)) + (a.val 1 7 - ((a.val 0 1 + a.val 1 2 - a.val 0 2) * 0 + (a.val 0 3 + a.val 3 6 - a.val 0 6) * 1)))
    linear_combination (norm := (ring_nf; simp [h2char])) h3 + h7 + h11

/-- A cochain supported on a single face, with total trace one. -/
def fundamentalDual : Cycle2 (R := ZMod 2) complex :=
  ⟨fun i j k => if (i,j,k) = (0,1,4) then 1 else 0, by
    intro i j k l h
    exact False.elim h⟩

/-- Sum cochain values on subtrees of the explicit dual spanning tree. -/
def tracePrimitive (b : C2 (Fin 9) (ZMod 2)) : C1 (Fin 9) (ZMod 2) :=
  fun i j => match i.val, j.val with
  | 0, 1 => b 0 1 6 + b 0 2 8 + b 0 6 8 + b 1 2 7 + b 1 6 7 + b 2 7 8 + b 3 5 6 + b 3 6 7 + b 5 6 8
  | 0, 3 => b 0 2 3 + b 2 3 5
  | 0, 4 => b 0 2 3 + b 0 3 4 + b 2 3 5 + b 3 4 7 + b 4 7 8
  | 0, 6 => b 0 2 8 + b 0 6 8 + b 2 7 8 + b 3 5 6 + b 5 6 8
  | 0, 8 => b 0 2 8 + b 2 7 8
  | 1, 4 => b 1 2 5 + b 1 4 5 + b 4 5 8
  | 1, 5 => b 1 2 5
  | 1, 6 => b 1 2 7 + b 1 6 7 + b 3 6 7
  | 1, 7 => b 1 2 7
  | 2, 3 => b 2 3 5
  | 2, 8 => b 2 7 8
  | 3, 4 => b 3 4 7 + b 4 7 8
  | 4, 5 => b 4 5 8
  | 4, 7 => b 4 7 8
  | 5, 6 => b 3 5 6
  | 6, 7 => b 3 6 7
  | 6, 8 => b 3 5 6 + b 5 6 8
  | _, _ => 0

/-- The dual-tree primitive reduces any two-cochain to its total trace. -/
theorem trace_normalization_on_faces (b : C2 (Fin 9) (ZMod 2)) (t : Fin 18) :
    b (facets t).1 (facets t).2.1 (facets t).2.2 -
      trace b * fundamentalDual.val (facets t).1 (facets t).2.1 (facets t).2.2 =
    delta1 (tracePrimitive b) (facets t).1 (facets t).2.1 (facets t).2.2 := by
  have h2char : (2 : ZMod 2) = 0 := by decide
  fin_cases t
  · change b 0 1 4 - trace b * 1 = (b 1 2 5 + b 1 4 5 + b 4 5 8) - (b 0 2 3 + b 0 3 4 + b 2 3 5 + b 3 4 7 + b 4 7 8) + (b 0 1 6 + b 0 2 8 + b 0 6 8 + b 1 2 7 + b 1 6 7 + b 2 7 8 + b 3 5 6 + b 3 6 7 + b 5 6 8)
    simp [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 0 1 6 - trace b * 0 = (b 1 2 7 + b 1 6 7 + b 3 6 7) - (b 0 2 8 + b 0 6 8 + b 2 7 8 + b 3 5 6 + b 5 6 8) + (b 0 1 6 + b 0 2 8 + b 0 6 8 + b 1 2 7 + b 1 6 7 + b 2 7 8 + b 3 5 6 + b 3 6 7 + b 5 6 8)
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 0 2 3 - trace b * 0 = (b 2 3 5) - (b 0 2 3 + b 2 3 5) + 0
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 0 2 8 - trace b * 0 = (b 2 7 8) - (b 0 2 8 + b 2 7 8) + 0
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 0 3 4 - trace b * 0 = (b 3 4 7 + b 4 7 8) - (b 0 2 3 + b 0 3 4 + b 2 3 5 + b 3 4 7 + b 4 7 8) + (b 0 2 3 + b 2 3 5)
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 0 6 8 - trace b * 0 = (b 3 5 6 + b 5 6 8) - (b 0 2 8 + b 2 7 8) + (b 0 2 8 + b 0 6 8 + b 2 7 8 + b 3 5 6 + b 5 6 8)
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 1 2 5 - trace b * 0 = 0 - (b 1 2 5) + 0
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 1 2 7 - trace b * 0 = 0 - (b 1 2 7) + 0
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 1 4 5 - trace b * 0 = (b 4 5 8) - (b 1 2 5) + (b 1 2 5 + b 1 4 5 + b 4 5 8)
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 1 6 7 - trace b * 0 = (b 3 6 7) - (b 1 2 7) + (b 1 2 7 + b 1 6 7 + b 3 6 7)
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 2 3 5 - trace b * 0 = 0 - 0 + (b 2 3 5)
    simp only [trace, facets, Fin.sum_univ_succ]
    ring
  · change b 2 7 8 - trace b * 0 = 0 - (b 2 7 8) + 0
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 3 4 7 - trace b * 0 = (b 4 7 8) - 0 + (b 3 4 7 + b 4 7 8)
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]
  · change b 3 5 6 - trace b * 0 = (b 3 5 6) - 0 + 0
    simp only [trace, facets, Fin.sum_univ_succ]
    ring
  · change b 3 6 7 - trace b * 0 = (b 3 6 7) - 0 + 0
    simp only [trace, facets, Fin.sum_univ_succ]
    ring
  · change b 4 5 8 - trace b * 0 = 0 - 0 + (b 4 5 8)
    simp only [trace, facets, Fin.sum_univ_succ]
    ring
  · change b 4 7 8 - trace b * 0 = 0 - 0 + (b 4 7 8)
    simp only [trace, facets, Fin.sum_univ_succ]
    ring
  · change b 5 6 8 - trace b * 0 = (b 3 5 6 + b 5 6 8) - 0 + (b 3 5 6)
    simp only [trace, facets, Fin.sum_univ_succ]
    apply sub_eq_zero.mp
    ring_nf
    simp [h2char]

end TopoAtlas.Cohomology.TorusExample
