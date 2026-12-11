import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-!
# The symplectic intersection form of a genus-g surface: algebraic model

The module here is `(ι → R × R)`, corresponding to the usual symplectic
basis `(aᵢ,bᵢ)` of first homology. The formula and nondegeneracy are verified.
The identification with topological homology, existence of the surface's
fundamental class, and Poincaré duality itself are not asserted here.
-/

namespace TopoAtlas.Duality

open scoped BigOperators

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Standard intersection form in a symplectic basis. -/
def intersection (a b : ι → R × R) : R :=
  ∑ i, ((a i).1 * (b i).2 - (a i).2 * (b i).1)

/-- Intersecting with zero gives zero. -/
theorem intersection_zero_right (a : ι → R × R) : intersection a 0 = 0 := by
  simp [intersection]

/-- The standard form is additive in its first argument. -/
theorem intersection_add_left (a b c : ι → R × R) :
    intersection (a + b) c = intersection a c + intersection b c := by
  unfold intersection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ((a i).1 + (b i).1) * (c i).2 - ((a i).2 + (b i).2) * (c i).1 = _
  ring

/-- The standard form is additive in its second argument. -/
theorem intersection_add_right (a b c : ι → R × R) :
    intersection a (b + c) = intersection a b + intersection a c := by
  unfold intersection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (a i).1 * ((b i).2 + (c i).2) - (a i).2 * ((b i).1 + (c i).1) = _
  ring

/-- Scalars in the first argument pull out of the form. -/
theorem intersection_smul_left (r : R) (a b : ι → R × R) :
    intersection (r • a) b = r * intersection a b := by
  unfold intersection
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (r * (a i).1) * (b i).2 - (r * (a i).2) * (b i).1 = _
  ring

/-- Scalars in the second argument pull out of the form. -/
theorem intersection_smul_right (r : R) (a b : ι → R × R) :
    intersection a (r • b) = r * intersection a b := by
  unfold intersection
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (a i).1 * (r * (b i).2) - (a i).2 * (r * (b i).1) = _
  ring

/-- The standard intersection form is alternating. -/
theorem intersection_self (a : ι → R × R) : intersection a a = 0 := by
  unfold intersection
  apply Finset.sum_eq_zero
  intro i _
  ring

/-- Interchanging the two classes changes the sign. -/
theorem intersection_skew (a b : ι → R × R) : intersection a b = -intersection b a := by
  unfold intersection
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [DecidableEq ι]

/-- The meridian coordinate vector at a specified handle. -/
def meridian (j : ι) : ι → R × R := fun i => if i = j then (1, 0) else (0, 0)

/-- The longitude coordinate vector at a specified handle. -/
def longitude (j : ι) : ι → R × R := fun i => if i = j then (0, 1) else (0, 0)

/-- Testing against a longitude extracts the meridian coefficient. -/
theorem intersection_longitude (a : ι → R × R) (j : ι) :
    intersection a (longitude j) = (a j).1 := by
  unfold intersection
  rw [Finset.sum_eq_single j]
  · simp [longitude]
  · intro i _ hij
    simp [longitude, hij]
  · intro h
    exact False.elim (h (Finset.mem_univ j))

/-- Testing against a meridian extracts the negative longitude coefficient. -/
theorem intersection_meridian (a : ι → R × R) (j : ι) :
    intersection a (meridian j) = -(a j).2 := by
  unfold intersection
  rw [Finset.sum_eq_single j]
  · simp [meridian]
  · intro i _ hij
    simp [meridian, hij]
  · intro h
    exact False.elim (h (Finset.mem_univ j))

/-- **Core linear-algebra theorem:** the intersection form has zero left radical. -/
theorem intersection_nondegenerate (a : ι → R × R)
    (h : ∀ b : ι → R × R, intersection a b = 0) : a = 0 := by
  funext i
  apply Prod.ext
  · have hi := h (longitude i)
    simpa [intersection_longitude] using hi
  · have hi := h (meridian i)
    have hz : -(a i).2 = 0 := by simpa [intersection_meridian] using hi
    exact neg_eq_zero.mp hz

/-- The right radical is also zero. -/
theorem intersection_right_nondegenerate (b : ι → R × R)
    (h : ∀ a : ι → R × R, intersection a b = 0) : b = 0 := by
  apply intersection_nondegenerate b
  intro a
  rw [intersection_skew, h, neg_zero]

end TopoAtlas.Duality
