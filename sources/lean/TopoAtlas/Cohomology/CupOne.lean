import TopoAtlas.Cohomology.GeneralOperations
import Mathlib.Algebra.Ring.Commute

/-!
# An explicit cup-one homotopy for the Alexander–Whitney product

Cup-one is built from actual front/back faces recursively. Its signed
homotopy equation is proved from the already verified Leibniz identity.
The formula is a cochain-level construction; no graded commutativity axiom
or perfect-pairing assumption is used.
-/

namespace TopoAtlas.Cohomology.General

variable {V R : Type*} [CommRing R]

/-- Explicit cup-one insertion homotopy, with first cochain degree p.
The second degree will be positive in the homotopy theorem. -/
def cupOne : ℕ → ℕ → RawCochain V R → RawCochain V R → RawCochain V R
  | 0, _, _, _, _ => 0
  | _+1, 0, _, _, _ => 0
  | _+1, _+1, _, _, [] => 0
  | p+1, q+1, f, g, x :: s =>
      (-1 : R)^(p*q) * cup q (fun t => g (x :: t)) (fun t => f (x :: t)) s +
        cupOne p (q+1) (fun t => f (x :: t)) g s

/-- Cup-one vanishes on the empty list, preserving ordinary boundary normalization. -/
theorem cupOne_nil (p q : ℕ) (f g : RawCochain V R) : cupOne p q f g [] = 0 := by
  cases p <;> cases q <;> rfl

/-- The explicit first-insertion and tail-insertion decomposition. -/
theorem cupOne_cons (p q : ℕ) (f g : RawCochain V R) (x : V) (s : List V) :
    cupOne (p+1) (q+1) f g (x :: s) =
      (-1 : R)^(p*q) * cup q (fun t => g (x :: t)) (fun t => f (x :: t)) s +
        cupOne p (q+1) (fun t => f (x :: t)) g s := rfl

/-- Cup-one preserves a difference in its first cochain. -/
theorem cupOne_sub_left (p q : ℕ) (f f' g : RawCochain V R) (s : List V) :
    cupOne p q (fun t => f t - f' t) g s = cupOne p q f g s - cupOne p q f' g s := by
  induction p generalizing f f' s with
  | zero => simp only [cupOne, sub_self]
  | succ p ih =>
    cases q with
    | zero => simp only [cupOne, sub_self]
    | succ q =>
      cases s with
      | nil => simp only [cupOne, sub_self]
      | cons x s =>
        simp only [cupOne, cup]
        rw [ih (fun t => f (x :: t)) (fun t => f' (x :: t)) s]
        ring

/-- **Core cochain homotopy:** cup-one connects AW to its graded transpose.
The second degree is q+1, and the full list has the corresponding degree+1 length. -/
theorem cupOne_homotopy (p q : ℕ) (f g : RawCochain V R) (s : List V)
    (hn : s.length = p+(q+1)+1) :
    delta (cupOne p (q+1) f g) s =
      cupOne (p+1) (q+1) (delta f) g s -
        (-1 : R)^p * cupOne p (q+2) f (delta g) s +
        (-1 : R)^p * cup p f g s -
        (-1 : R)^p * (-1 : R)^(p*(q+1)) * cup (q+1) g f s := by
  induction p generalizing f s with
  | zero =>
    cases s with
    | nil => simp at hn
    | cons x s =>
      have hs : s.length = q+1 := by simp only [List.length_cons] at hn; omega
      have hd : (s.drop q).length = 1 := by rw [List.length_drop, hs]; omega
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hd
      have ht : s.take (q+1) = s := by rw [← hs, List.take_length]
      simp only [cupOne, delta_zero, pow_zero, one_mul, zero_mul, zero_add, sub_zero,
        cup, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, ht, hy, delta]
      ring
  | succ p ih =>
    cases s with
    | nil => simp at hn
    | cons x s =>
      have hs : s.length = p+(q+1)+1 := by simp only [List.length_cons] at hn; omega
      have hf : (fun t => delta f (x :: t)) =
          (fun t => f t - delta (fun u => f (x :: u)) t) := by funext t; rw [delta]
      rw [delta]
      change cupOne (p+1) (q+1) f g s -
        delta (fun t => (-1 : R)^(p*q) *
          cup q (fun u => g (x :: u)) (fun u => f (x :: u)) t +
          cupOne p (q+1) (fun u => f (x :: u)) g t) s = _
      rw [delta_add, delta_const_mul,
        leibniz q (fun u => g (x :: u)) (fun u => f (x :: u)) s (by omega),
        ih (fun u => f (x :: u)) s hs]
      simp only [cupOne_cons]
      rw [hf, cupOne_sub_left]
      simp only [cup, List.take_succ_cons, List.drop_succ_cons, delta,
        Nat.add_mul, Nat.mul_add, Nat.mul_one, one_mul, pow_add, pow_succ]
      rcases neg_one_pow_eq_or R p with hp | hp <;> rw [hp] <;> ring

end TopoAtlas.Cohomology.General
