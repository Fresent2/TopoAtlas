import TopoAtlas.CharacteristicClasses.CechOne
import TopoAtlas.Cohomology.ProductDescent
import TopoAtlas.Foundations.ChainComplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses for the abstract structures

These finite examples are checked by the Lean kernel, without `native_decide`.
They test non-vacuity: the cohomology and cocycle constructions have actual
nontrivial models.
-/

namespace TopoAtlas.Examples

/-- The nerve of the boundary of one triangle has three vertices, all three
edges, and no filled two-face. -/
def triangleBoundaryFace : Fin 3 → Fin 3 → Fin 3 → Prop := fun _ _ _ => False

/-- Put a nontrivial orientation transition on one edge of the triangular loop. -/
def mobiusTransition : CechOne.Cocycle triangleBoundaryFace (ZMod 2) where
  val i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  diagonal := by decide
  skew := by decide
  triangle _ _ _ h := False.elim h

/-- The loop of the model has odd transition parity. -/
theorem mobius_holonomy : CechOne.holonomy mobiusTransition 0 1 2 = 1 := by decide

/-- The finite transition cocycle cannot be trivialized by changing local frames. -/
theorem mobius_class_nontrivial :
    CechOne.classOf mobiusTransition ≠
      CechOne.classOf (CechOne.zero : CechOne.Cocycle triangleBoundaryFace (ZMod 2)) := by
  apply CechOne.nonzero_holonomy_obstructs_triviality mobiusTransition 0 1 2
  rw [mobius_holonomy]
  exact one_ne_zero

/-- Changing the frame at one vertex preserves the nontrivial class. -/
theorem mobius_gauge_invariant (b : Fin 3 → ZMod 2) :
    CechOne.classOf (CechOne.gauge mobiusTransition b) =
      CechOne.classOf mobiusTransition :=
  CechOne.class_gauge_invariant mobiusTransition b

/-- A square-zero differential ring with a nonzero cohomology unit. -/
def zeroDifferential : Cohomology.DifferentialRing (ZMod 2) where
  d := 0
  square_zero _ := rfl
  leibniz _ _ := by simp

/-- The cohomology quotient is not forced to collapse by its assumptions. -/
theorem zeroDifferential_unit_nonzero : zeroDifferential.classOf 1 ≠ 0 := by
  intro h
  change zeroDifferential.classOf 1 = zeroDifferential.classOf 0 at h
  obtain ⟨u, hu⟩ := (zeroDifferential.classOf_eq_iff 1 0).1 h
  change (0 : ZMod 2) = 1 - 0 at hu
  norm_num at hu

/-- A chain complex with zero differentials, modelling the cellular chain
pattern of the circle or torus after independent topological identification. -/
def zeroComplex (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    ThreeTerm R R M R where
  d₂ := 0
  d₁ := 0
  square_zero := by simp

/-- Every element is a cycle in a zero-differential complex. -/
theorem zeroComplex_cycles (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    (zeroComplex R M).cycles = ⊤ := by
  ext x
  simp [ThreeTerm.cycles, zeroComplex]

/-- Only zero is a boundary in a zero-differential complex. -/
theorem zeroComplex_boundaries (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    (zeroComplex R M).boundaries = ⊥ := by
  simp [ThreeTerm.boundaries, zeroComplex]

/-- Distinct cycles give distinct homology classes when the differentials vanish. -/
theorem zeroComplex_class_injective (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Function.Injective (zeroComplex R M).classOf := by
  intro x y h
  have hd := ((zeroComplex R M).classOf_eq_iff x y).1 h
  rw [zeroComplex_boundaries] at hd
  apply Subtype.ext
  exact sub_eq_zero.mp hd

end TopoAtlas.Examples
