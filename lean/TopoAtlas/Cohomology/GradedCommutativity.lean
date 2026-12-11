import TopoAtlas.Cohomology.CupOne

/-!
# Graded commutativity from the explicit cup-one homotopy

The cochain homotopy terms containing δa or δb vanish on actual subfaces of
a simplex. This produces a genuine boundary witnessing graded commutativity
in every natural degree. Degree zero is handled separately, preserving the
ordinary H⁰ convention established in `GeneralCohomology`.
-/

namespace TopoAtlas.Cohomology.General

variable {V R : Type*} [CommRing R]

/-- Cup-one uses only actual subfaces of the correct degree in its first cochain. -/
theorem cupOne_vanish_left (p q : ℕ) (f g : RawCochain V R) (s : List V)
    (hn : s.length = p+(q+1))
    (hf : ∀ t, t.Sublist s → t.length = p+1 → f t = 0) : cupOne p (q+1) f g s = 0 := by
  induction p generalizing f s with
  | zero => rfl
  | succ p ih =>
    cases s with
    | nil => rfl
    | cons x s =>
      have hs : s.length = p+(q+1) := by simp only [List.length_cons] at hn; omega
      have hface := hf (x :: s.drop q) ((List.drop_sublist q s).cons₂ x)
        (by simp only [List.length_cons, List.length_drop]; omega)
      have htail : cupOne p (q+1) (fun t => f (x :: t)) g s = 0 := by
        apply ih (fun t => f (x :: t)) s hs
        intro t ht hl
        exact hf (x :: t) (ht.cons₂ x) (by simp only [List.length_cons]; omega)
      rw [cupOne_cons]
      change (-1 : R)^(p*q) * (g (x :: s.take (q+1)) * f (x :: s.drop q)) + _ = 0
      rw [hface, htail]
      ring

/-- Cup-one uses only actual subfaces of the correct degree in its second cochain. -/
theorem cupOne_vanish_right (p q : ℕ) (f g : RawCochain V R) (s : List V)
    (hn : s.length = p+(q+1))
    (hg : ∀ t, t.Sublist s → t.length = q+2 → g t = 0) : cupOne p (q+1) f g s = 0 := by
  induction p generalizing f s with
  | zero => rfl
  | succ p ih =>
    cases s with
    | nil => rfl
    | cons x s =>
      have hs : s.length = p+(q+1) := by simp only [List.length_cons] at hn; omega
      have hface := hg (x :: s.take (q+1)) ((List.take_sublist (q+1) s).cons₂ x)
        (by simp only [List.length_cons, List.length_take]; omega)
      have htail : cupOne p (q+1) (fun t => f (x :: t)) g s = 0 := by
        apply ih (fun t => f (x :: t)) s hs
        intro t ht hl
        exact hg t (ht.trans (List.sublist_cons_self x s)) hl
      rw [cupOne_cons]
      change (-1 : R)^(p*q) * (g (x :: s.take (q+1)) * f (x :: s.drop q)) + _ = 0
      rw [hface, htail]
      ring

variable [LinearOrder V] (K : OrderedComplex V)

/-- The signed cup-one expression is the actual boundary witnessing interchange. -/
theorem cupOne_related (p q : ℕ) (a : Cycle (R := R) K p) (b : Cycle (R := R) K (q+1)) :
    Related K (p+(q+1)) (cupCycle K p (q+1) a b)
      (reindexCycle K (Nat.add_comm (q+1) p)
        (smulCycle K ((q+1)+p) ((-1 : R)^(p*(q+1))) (cupCycle K (q+1) p b a))) := by
  refine ⟨fun s => (-1 : R)^p * cupOne p (q+1) a.val b.val s, ?_, ?_⟩
  · simp only [cupOne_nil, mul_zero]
  · intro s hs hn
    have hleft : cupOne (p+1) (q+1) (delta a.val) b.val s = 0 := by
      apply cupOne_vanish_left (p+1) q (delta a.val) b.val s (by omega)
      intro t ht hl
      exact a.property t (K.sublist_closed ht hs) hl
    have hright : cupOne p (q+2) a.val (delta b.val) s = 0 := by
      apply cupOne_vanish_right p (q+1) a.val (delta b.val) s (by omega)
      intro t ht hl
      exact b.property t (K.sublist_closed ht hs) hl
    change cup p a.val b.val s - (-1 : R)^(p*(q+1)) * cup (q+1) b.val a.val s = _
    rw [delta_const_mul, cupOne_homotopy p q a.val b.val s hn, hleft, hright]
    rcases neg_one_pow_eq_or R p with hp | hp <;> rw [hp] <;> ring

/-- The degree-zero factor is central on supported cochains, with no augmentation. -/
theorem cup_related_zero (p : ℕ) (a : Cycle (R := R) K p) (b : Cycle (R := R) K 0) :
    Related K (p+0) (cupCycle K p 0 a b)
      (reindexCycle K (Nat.add_comm 0 p)
        (smulCycle K (0+p) ((-1 : R)^(p*0)) (cupCycle K 0 p b a))) := by
  apply related_of_agree K (p+0)
  intro s hs hn
  cases p with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hn
    simp only [cupCycle, reindexCycle, smulCycle, cup, Nat.mul_zero, pow_zero,
      List.take_succ_cons, List.take_zero, List.drop_zero, one_mul]
    ring
  | succ p =>
    cases s with
    | nil => simp at hn
    | cons x s =>
      have hlen : s.length = p+1 := by simp only [List.length_cons] at hn; omega
      have hd : (s.drop p).length = 1 := by rw [List.length_drop, hlen]; omega
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hd
      have ht : s.take (p+1) = s := by rw [← hlen, List.take_length]
      have hface : K.simplex (x :: s.drop p) := K.sublist_closed ((List.drop_sublist p s).cons₂ x) hs
      rw [hy] at hface
      have hb := b.property [x,y] hface rfl
      simp only [delta, sub_zero] at hb
      have hbyx := sub_eq_zero.mp hb
      change cup (p+1) a.val b.val (x :: s) = (-1 : R)^((p+1)*0) * cup 0 b.val a.val (x :: s)
      simp only [cup, Nat.mul_zero, pow_zero, one_mul, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, ht, hy, hbyx]
      ring

/-- **Core graded-ring theorem:** all actual cohomology degrees satisfy the graded sign law.
The proof uses an explicitly constructed cup-one boundary and separate ordinary H⁰ cases. -/
theorem cupClass_graded_commutative (p q : ℕ) (a : H (R := R) K p) (b : H (R := R) K q) :
    cupClass K p q a b =
      reindex K (Nat.add_comm q p) (smulClass K (q+p) ((-1 : R)^(p*q)) (cupClass K q p b a)) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply Quotient.sound
  cases q with
  | zero => exact cup_related_zero K p a b
  | succ q => exact cupOne_related K p q a b

end TopoAtlas.Cohomology.General
