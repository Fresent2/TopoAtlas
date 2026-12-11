import TopoAtlas.Cohomology.LowDegreeCup
import Mathlib.Data.ZMod.Basic

/-!
# Changes of orientation signs on an arbitrary ordered nerve skeleton

Unlike `CechOne`, the model here permits missing edges and missing triangles.
It uses the actual supported cohomology quotient from `LowDegreeCup`.
The map F₂ → {1,-1} is constructed in integers and proved multiplicative.
No assertion identifies these finite data with an arbitrary vector bundle;
that geometric transition-function and comparison bridge is separate work.
-/

namespace TopoAtlas.OrientationGauge

open Cohomology.LowDegree

variable {V R : Type*} [LinearOrder V] [CommRing R] (K : ThreeSkeleton V)

/-- The zero cocycle on the actual admitted triangles. -/
def zeroCycle : Cycle1 (R := R) K := ⟨0, by simp [delta1]⟩

/-- Change local frames by a vertex cochain, on a possibly non-complete nerve. -/
def gauge (a : Cycle1 (R := R) K) (b : V → R) : Cycle1 (R := R) K :=
  ⟨fun i j => b i + a.val i j - b j, by
    intro i j k h
    calc
      delta1 (fun i j => b i + a.val i j - b j) i j k = delta1 a.val i j k := by
        simp only [delta1]
        ring
      _ = 0 := a.property i j k h⟩

/-- Changing all frames by zero preserves the cocycle. -/
theorem gauge_zero (a : Cycle1 (R := R) K) : gauge K a 0 = a := by
  apply Subtype.ext
  funext i j
  simp [gauge]

/-- Two successive frame changes add their vertex cochains. -/
theorem gauge_add (a : Cycle1 (R := R) K) (b c : V → R) :
    gauge K (gauge K a b) c = gauge K a (b + c) := by
  apply Subtype.ext
  funext i j
  simp only [gauge, Pi.add_apply]
  ring

/-- A frame change has an explicit inverse. -/
theorem gauge_inverse (a : Cycle1 (R := R) K) (b : V → R) :
    gauge K (gauge K a b) (-b) = a := by
  rw [gauge_add, add_neg_cancel, gauge_zero]

/-- A frame change is an actual coboundary in the supported cochain complex. -/
theorem gauge_related (a : Cycle1 (R := R) K) (b : V → R) :
    Related1 K (gauge K a b) a := by
  refine ⟨-b, ?_⟩
  intro i j _
  simp only [gauge, delta0, Pi.neg_apply]
  ring

/-- **Core invariant:** frame changes preserve H¹ even when edges are missing. -/
theorem class_gauge_invariant (a : Cycle1 (R := R) K) (b : V → R) :
    (Quotient.mk _ (gauge K a b) : H1 K) = Quotient.mk _ a :=
  Quotient.sound (gauge_related K a b)

/-- A class vanishes exactly when its edge data can be trivialized by local frames. -/
theorem class_zero_iff_trivializable (a : Cycle1 (R := R) K) :
    (Quotient.mk _ a : H1 K) = Quotient.mk _ (zeroCycle K) ↔
      ∃ b : V → R, ∀ i j, K.edge i j → (gauge K a b).val i j = 0 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Quotient.exact h
    refine ⟨b, ?_⟩
    intro i j he
    have hab := hb i j he
    change a.val i j - 0 = b j - b i at hab
    change b i + a.val i j - b j = 0
    rw [sub_zero] at hab
    rw [hab]
    ring
  · rintro ⟨b, hb⟩
    apply Quotient.sound
    refine ⟨b, ?_⟩
    intro i j he
    have hab := hb i j he
    change b i + a.val i j - b j = 0 at hab
    change a.val i j - 0 = b j - b i
    calc
      a.val i j - 0 = (b i + a.val i j - b j) + (b j - b i) := by ring
      _ = b j - b i := by rw [hab, zero_add]

/-- Convert a mod-two additive sign into an integer multiplicative sign. -/
def sign (r : ZMod 2) : ℤ := if r = 0 then 1 else -1

/-- Addition of mod-two signs is multiplication of orientation signs. -/
theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  revert a b
  decide

/-- Negating a mod-two sign preserves its orientation sign. -/
theorem sign_neg (a : ZMod 2) : sign (-a) = sign a := by
  revert a
  decide

/-- The positive sign corresponds exactly to the zero mod-two class. -/
theorem sign_eq_one_iff (a : ZMod 2) : sign a = 1 ↔ a = 0 := by
  revert a
  decide

/-- Each orientation sign is its own inverse. -/
theorem sign_square (a : ZMod 2) : sign a * sign a = 1 := by
  revert a
  decide

/-- A transition sign is always a nonzero integer. -/
theorem sign_nonzero (a : ZMod 2) : sign a ≠ 0 := by
  revert a
  decide

/-- Multiplicative signs attached to the ordered edges of the nerve. -/
def transitionSign (a : Cycle1 (R := ZMod 2) K) (i j : V) : ℤ := sign (a.val i j)

/-- On every actual triangle, the multiplicative transition cocycle law holds. -/
theorem transition_cocycle (a : Cycle1 (R := ZMod 2) K) {i j k : V}
    (h : K.triangle i j k) :
    transitionSign K a i j * transitionSign K a j k = transitionSign K a i k := by
  have ha := a.property i j k h
  have ha' : a.val i j + a.val j k = a.val i k := by
    apply sub_eq_zero.mp
    calc
      a.val i j + a.val j k - a.val i k = delta1 a.val i j k := by simp only [delta1]; ring
      _ = 0 := ha
  unfold transitionSign
  rw [← sign_add, ha']

/-- **Core sign bridge:** reversing local orientations gives the usual conjugation law. -/
theorem transition_gauge (a : Cycle1 (R := ZMod 2) K) (b : V → ZMod 2) (i j : V) :
    transitionSign K (gauge K a b) i j =
      sign (b i) * transitionSign K a i j * sign (b j) := by
  simp only [transitionSign, gauge, sub_eq_add_neg, sign_add, sign_neg]

/-- Vanishing of the additive class is exactly consistent positive transition signs. -/
theorem class_zero_iff_positive_frames (a : Cycle1 (R := ZMod 2) K) :
    (Quotient.mk _ a : H1 K) = Quotient.mk _ (zeroCycle K) ↔
      ∃ b : V → ZMod 2, ∀ i j, K.edge i j → transitionSign K (gauge K a b) i j = 1 := by
  rw [class_zero_iff_trivializable]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro i j he
    exact (sign_eq_one_iff _).mpr (hb i j he)
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro i j he
    exact (sign_eq_one_iff _).mp (hb i j he)

end TopoAtlas.OrientationGauge
