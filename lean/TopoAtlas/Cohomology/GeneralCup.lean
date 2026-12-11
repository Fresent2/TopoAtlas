import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Alexander–Whitney cochains in arbitrary degrees

Simplices are actual ordered vertex lists. The differential is defined by
alternating removal of vertices, with its recursive presentation proved
equal to the explicit indexed face sum. Cup uses front and back lists with
one shared vertex. Neither square-zero nor Leibniz is an assumed field.
-/

namespace TopoAtlas.Cohomology.General

open scoped BigOperators

variable {V R : Type*} [CommRing R]

/-- Raw list cochains, before imposing a degree or simplex support. -/
abbrev RawCochain (V R : Type*) := List V → R

/-- The alternating-face differential in its structural recursive form. -/
def delta (f : RawCochain V R) : RawCochain V R
  | [] => 0
  | x :: s => f s - delta (fun t => f (x :: t)) s

/-- The recursive differential is the usual signed sum over deleted vertices. -/
theorem delta_eq_face_sum (f : RawCochain V R) (s : List V) :
    delta f s = ∑ i ∈ Finset.range s.length, (-1 : R)^i * f (s.eraseIdx i) := by
  induction s generalizing f with
  | nil => simp [delta]
  | cons x s ih =>
    rw [delta, ih]
    simp only [List.length_cons, Finset.sum_range_succ', List.eraseIdx_cons_zero,
      List.eraseIdx_cons_succ, pow_zero, one_mul, pow_succ, mul_neg_one,
      neg_mul, Finset.sum_neg_distrib]
    ring

/-- The alternating-face differential preserves sums. -/
theorem delta_add (f g : RawCochain V R) (s : List V) :
    delta (fun t => f t + g t) s = delta f s + delta g s := by
  induction s generalizing f g with
  | nil => simp [delta]
  | cons x s ih =>
    simp only [delta]
    rw [ih]
    ring

/-- The differential preserves differences. -/
theorem delta_sub (f g : RawCochain V R) (s : List V) :
    delta (fun t => f t - g t) s = delta f s - delta g s := by
  induction s generalizing f g with
  | nil => simp [delta]
  | cons x s ih =>
    simp only [delta]
    rw [ih]
    ring

/-- Constant coefficients can be moved through the differential. -/
theorem delta_const_mul (r : R) (f : RawCochain V R) (s : List V) :
    delta (fun t => r * f t) s = r * delta f s := by
  induction s generalizing f with
  | nil => simp [delta]
  | cons x s ih =>
    simp only [delta]
    rw [ih]
    ring

/-- The zero cochain has zero differential. -/
theorem delta_zero (s : List V) : delta (fun _ => (0 : R)) s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [delta, ih, sub_zero]

/-- Negation commutes with the alternating differential. -/
theorem delta_neg (f : RawCochain V R) (s : List V) :
    delta (fun t => -f t) s = -delta f s := by
  simpa only [neg_one_mul] using delta_const_mul (-1 : R) f s

/-- On a singleton the only face is the empty list. -/
theorem delta_singleton (f : RawCochain V R) (x : V) : delta f [x] = f [] := by
  simp only [delta, sub_zero]

/-- The alternating differential squares to zero on arbitrary list cochains. -/
theorem delta_delta (f : RawCochain V R) (s : List V) : delta (delta f) s = 0 := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih =>
    change delta f s - delta (fun t => f t - delta (fun u => f (x :: u)) t) s = 0
    rw [delta_sub, ih]
    ring

/-- Front/back Alexander–Whitney formula; the index p is the degree of f. -/
def cup (p : ℕ) (f g : RawCochain V R) (s : List V) : R :=
  f (s.take (p+1)) * g (s.drop p)

/-- Prefixing a vertex shifts the front degree by one. -/
theorem cup_succ_cons (p : ℕ) (f g : RawCochain V R) (x : V) (s : List V) :
    cup (p+1) f g (x :: s) = cup p (fun t => f (x :: t)) g s := rfl

/-- In degree zero, the front face is precisely the first vertex. -/
theorem cup_zero_cons (f g : RawCochain V R) (x : V) (s : List V) :
    cup 0 f g (x :: s) = f [x] * g (x :: s) := rfl

/-- **Core arbitrary-degree identity:** the actual AW formula satisfies signed Leibniz.
The list length bound ensures both required front faces exist. -/
theorem leibniz (p : ℕ) (f g : RawCochain V R) (s : List V)
    (h : p + 2 ≤ s.length) :
    delta (cup p f g) s = cup (p+1) (delta f) g s + (-1 : R)^p * cup p f (delta g) s := by
  induction p generalizing f s with
  | zero =>
    cases s with
    | nil => simp at h
    | cons x s =>
      cases s with
      | nil => simp at h
      | cons y s =>
        rw [delta]
        simp only [cup_zero_cons]
        rw [delta_const_mul]
        simp only [cup, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, delta, pow_zero]
        ring
  | succ p ih =>
    cases s with
    | nil => simp at h
    | cons x s =>
      have hs : p + 2 ≤ s.length := by
        simp only [List.length_cons] at h
        omega
      change cup (p+1) f g s - delta (cup p (fun t => f (x :: t)) g) s =
        cup (p+2) (delta f) g (x :: s) + (-1 : R)^(p+1) * cup (p+1) f (delta g) (x :: s)
      rw [ih _ s hs]
      simp only [cup, List.take_succ_cons, List.drop_succ_cons, delta, pow_succ]
      ring

/-- **Arbitrary-degree associativity:** the shared front/back vertices agree exactly. -/
theorem cup_associative (p q : ℕ) (f g h : RawCochain V R) (s : List V) :
    cup (p+q) (cup p f g) h s = cup p f (cup q g h) s := by
  unfold cup
  rw [List.take_take, List.drop_take, List.drop_drop]
  have hm : min (p+1) (p+q+1) = p+1 := by omega
  have hs : p+q+1-p = q+1 := by omega
  rw [hm, hs]
  exact mul_assoc _ _ _

end TopoAtlas.Cohomology.General
