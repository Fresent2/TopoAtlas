import Mathlib.RingTheory.Congruence.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Product descent for signless differential rings

This is the algebraic descent mechanism for a cup product in characteristic
 two, after forgetting the grading. It assumes a square-zero additive
 derivation and proves the quotient multiplication. It does not assert that
 singular cochains, their Alexander–Whitney product, or the graded Leibniz
 rule have already been constructed in this project.
-/

namespace TopoAtlas.Cohomology

/-- A ring with a square-zero additive derivation and no degree sign.
The characteristic-two total cochain algebra is a motivating example. -/
structure DifferentialRing (A : Type*) [Ring A] where
  d : A →+ A
  square_zero : ∀ a, d (d a) = 0
  leibniz : ∀ a b, d (a * b) = d a * b + a * d b

namespace DifferentialRing

variable {A : Type*} [Ring A] (D : DifferentialRing A)

/-- The unit is closed. -/
theorem d_one : D.d 1 = 0 := by
  have h := D.leibniz 1 1
  simp only [mul_one, one_mul] at h
  have h' : D.d 1 + 0 = D.d 1 + D.d 1 := by simpa using h
  exact (add_left_cancel h').symm

/-- The product of closed elements is closed. -/
theorem closed_mul {a b : A} (ha : D.d a = 0) (hb : D.d b = 0) :
    D.d (a * b) = 0 := by
  rw [D.leibniz, ha, hb, zero_mul, mul_zero, add_zero]

/-- Closed elements form a subring. -/
def cycles : Subring A where
  carrier := {a | D.d a = 0}
  zero_mem' := map_zero D.d
  one_mem' := D.d_one
  add_mem' ha hb := by simp only [Set.mem_setOf_eq] at *; rw [map_add, ha, hb, add_zero]
  mul_mem' := D.closed_mul
  neg_mem' ha := by simp only [Set.mem_setOf_eq] at *; rw [map_neg, ha, neg_zero]

/-- A boundary is always closed. -/
theorem boundary_closed (a : A) : D.d a ∈ D.cycles := D.square_zero a

/-- A boundary multiplied on the right by a cycle is a boundary. -/
theorem boundary_mul_cycle (u : A) (b : D.cycles) :
    D.d (u * b) = D.d u * b := by
  rw [D.leibniz, b.property, mul_zero, add_zero]

/-- A cycle multiplied on the right by a boundary is a boundary. -/
theorem cycle_mul_boundary (a : D.cycles) (v : A) :
    D.d ((a : A) * v) = a * D.d v := by
  rw [D.leibniz, a.property, zero_mul, zero_add]

/-- Two cycles are cohomologous if their difference is a boundary. -/
def Related (a b : D.cycles) : Prop := ∃ u : A, D.d u = (a : A) - b

/-- Reflexivity of the cohomology relation. -/
theorem related_refl (a : D.cycles) : D.Related a a := by
  refine ⟨0, ?_⟩
  rw [map_zero, sub_self]

/-- Symmetry of the cohomology relation. -/
theorem related_symm {a b : D.cycles} (h : D.Related a b) : D.Related b a := by
  obtain ⟨u, hu⟩ := h
  refine ⟨-u, ?_⟩
  rw [map_neg, hu]
  abel

/-- Transitivity of the cohomology relation. -/
theorem related_trans {a b c : D.cycles} (h : D.Related a b) (h' : D.Related b c) :
    D.Related a c := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  refine ⟨u + v, ?_⟩
  rw [map_add, hu, hv]
  abel

/-- Addition does not depend on the chosen cycle representatives. -/
theorem add_representative_independent {a a' b b' : D.cycles}
    (ha : D.Related a a') (hb : D.Related b b') : D.Related (a + b) (a' + b') := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u + v, ?_⟩
  rw [map_add, hu, hv]
  change (a : A) - a' + ((b : A) - b') = ((a : A) + b) - ((a' : A) + b')
  abel

/-- **Core descent lemma:** multiplication does not depend on either representative. -/
theorem product_representative_independent {a a' b b' : D.cycles}
    (ha : D.Related a a') (hb : D.Related b b') : D.Related (a * b) (a' * b') := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u * b + (a' : A) * v, ?_⟩
  rw [map_add, D.boundary_mul_cycle, D.cycle_mul_boundary, hu, hv]
  change ((a : A) - a') * b + (a' : A) * ((b : A) - b') =
    (a : A) * b - (a' : A) * b'
  noncomm_ring

/-- The cycle relation is a ring congruence, with preservation proved above. -/
def congruence : RingCon D.cycles where
  r := D.Related
  iseqv := ⟨D.related_refl, D.related_symm, D.related_trans⟩
  add' := D.add_representative_independent
  mul' := D.product_representative_independent

/-- Cohomology as a quotient ring of closed elements. -/
abbrev Cohomology := D.congruence.Quotient

/-- The cycle-to-class homomorphism. -/
def classOf : D.cycles →+* D.Cohomology := D.congruence.mk'

/-- The quotient product is represented by the product of cycles. -/
theorem classOf_mul (a b : D.cycles) : D.classOf (a * b) = D.classOf a * D.classOf b :=
  map_mul D.classOf a b

/-- The quotient addition is represented by the sum of cycles. -/
theorem classOf_add (a b : D.cycles) : D.classOf (a + b) = D.classOf a + D.classOf b :=
  map_add D.classOf a b

/-- Equality in the quotient is exactly cohomology of representatives. -/
theorem classOf_eq_iff (a b : D.cycles) :
    D.classOf a = D.classOf b ↔ D.Related a b := D.congruence.eq

/-- Exact cycles represent the zero class. -/
theorem boundary_class_zero (u : A) :
    D.classOf ⟨D.d u, D.boundary_closed u⟩ = 0 := by
  change D.classOf ⟨D.d u, D.boundary_closed u⟩ = D.classOf 0
  apply (D.classOf_eq_iff _ _).2
  exact ⟨u, by simp⟩

/-- The descended product is associative. -/
theorem product_associative (a b c : D.Cohomology) : (a * b) * c = a * (b * c) :=
  mul_assoc a b c

/-- The unit of the cycle ring descends to a unit on cohomology. -/
theorem classOf_one : D.classOf 1 = 1 := map_one D.classOf

end DifferentialRing
end TopoAtlas.Cohomology
