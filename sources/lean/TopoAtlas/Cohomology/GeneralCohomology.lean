import TopoAtlas.Cohomology.GeneralCup

/-!
# Supported cohomology and arbitrary-degree cup descent

A degree-n cochain is observed only on actual (n+1)-vertex simplices. Lists
outside that support carry no cohomological information. Primitive cochains
used in the boundary relation vanish on the empty list: this deliberately
keeps the incoming boundaries of ordinary H⁰ equal to zero, rather than
silently constructing reduced cohomology.
-/

namespace TopoAtlas.Cohomology.General

variable {V R : Type*} [LinearOrder V] [CommRing R]

/-- An ordered simplicial complex, closed under actual vertex sublists. -/
structure OrderedComplex (V : Type*) [LinearOrder V] where
  simplex : List V → Prop
  ordered : ∀ {s}, simplex s → s.Pairwise (· < ·)
  sublist_closed : ∀ {s t}, t.Sublist s → simplex s → simplex t

variable (K : OrderedComplex V)

/-- Closed degree-n cochains; closure is tested only on actual (n+2)-vertex simplices. -/
def Cycle (n : ℕ) :=
  {a : RawCochain V R // ∀ s, K.simplex s → s.length = n+2 → delta a s = 0}

/-- Supported cohomology relation with zero incoming boundary at degree zero. -/
def Related (n : ℕ) (a b : Cycle (R := R) K n) : Prop :=
  ∃ u : RawCochain V R, u [] = 0 ∧
    ∀ s, K.simplex s → s.length = n+1 → a.val s - b.val s = delta u s

/-- The boundary relation is reflexive. -/
theorem related_refl (n : ℕ) (a : Cycle (R := R) K n) : Related K n a a := by
  refine ⟨fun _ => 0, rfl, ?_⟩
  intro s _ _
  rw [sub_self, delta_zero]

/-- The boundary relation is symmetric. -/
theorem related_symm (n : ℕ) {a b : Cycle (R := R) K n} (h : Related K n a b) :
    Related K n b a := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨fun s => -u s, by change -u [] = 0; rw [hu, neg_zero], ?_⟩
  intro s hs hn
  rw [delta_neg, ← h s hs hn]
  ring

/-- The boundary relation is transitive. -/
theorem related_trans (n : ℕ) {a b c : Cycle (R := R) K n}
    (h : Related K n a b) (h' : Related K n b c) : Related K n a c := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h'⟩ := h'
  refine ⟨fun s => u s + v s, by change u [] + v [] = 0; rw [hu, hv, add_zero], ?_⟩
  intro s hs hn
  rw [delta_add, ← h s hs hn, ← h' s hs hn]
  ring

/-- The actual equivalence relation on degree-n cycles. -/
def cycleSetoid (n : ℕ) : Setoid (Cycle (R := R) K n) where
  r := Related K n
  iseqv := ⟨related_refl K n, related_symm K n, related_trans K n⟩

/-- Ordinary simplicial cohomology in each degree, as a supported cycle quotient. -/
abbrev H (n : ℕ) := Quotient (cycleSetoid (R := R) K n)

/-- Changes to irrelevant list values do not change a cohomology class. -/
theorem related_of_agree (n : ℕ) {a b : Cycle (R := R) K n}
    (h : ∀ s, K.simplex s → s.length = n+1 → a.val s = b.val s) : Related K n a b := by
  refine ⟨fun _ => 0, rfl, ?_⟩
  intro s hs hn
  rw [h s hs hn, sub_self, delta_zero]

/-- In degree zero, equivalence is equality on actual vertices: no augmentation is hidden. -/
theorem related_zero_iff (a b : Cycle (R := R) K 0) :
    Related K 0 a b ↔ ∀ x, K.simplex [x] → a.val [x] = b.val [x] := by
  constructor
  · rintro ⟨u, hu, h⟩ x hx
    have he := h [x] hx rfl
    rw [delta_singleton, hu] at he
    exact sub_eq_zero.mp he
  · intro h
    apply related_of_agree K 0
    intro s hs hn
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hn
    exact h x hs

/-- The actual cup formula maps closed cochains of degrees p and q to degree p+q. -/
def cupCycle (p q : ℕ) (a : Cycle (R := R) K p) (b : Cycle (R := R) K q) :
    Cycle (R := R) K (p+q) :=
  ⟨cup p a.val b.val, by
    intro s hs hn
    have hf : K.simplex (s.take (p+2)) := K.sublist_closed (List.take_sublist _ _) hs
    have hb : K.simplex (s.drop p) := K.sublist_closed (List.drop_sublist _ _) hs
    have hfl : (s.take (p+2)).length = p+2 := by
      rw [List.length_take]
      omega
    have hbl : (s.drop p).length = q+2 := by
      rw [List.length_drop]
      omega
    rw [leibniz p a.val b.val s (by omega)]
    change delta a.val (s.take (p+2)) * b.val (s.drop (p+1)) +
      (-1 : R)^p * (a.val (s.take (p+1)) * delta b.val (s.drop p)) = 0
    rw [a.property _ hf hfl, b.property _ hb hbl]
    ring⟩

/-- Changing the left representative changes cup by an actual boundary in all degrees. -/
theorem cup_related_left (p q : ℕ) {a a' : Cycle (R := R) K p}
    (ha : Related K p a a') (b : Cycle (R := R) K q) :
    Related K (p+q) (cupCycle K p q a b) (cupCycle K p q a' b) := by
  obtain ⟨u, hu, ha⟩ := ha
  cases p with
  | zero =>
    apply related_of_agree K (0+q)
    intro s hs hn
    have hlen : (s.take 1).length = 1 := by rw [List.length_take]; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have he := ha (s.take 1) (K.sublist_closed (List.take_sublist _ _) hs) hlen
    rw [hx, delta_singleton, hu] at he
    change cup 0 a.val b.val s = cup 0 a'.val b.val s
    unfold cup
    rw [hx, sub_eq_zero.mp he]
  | succ p =>
    refine ⟨cup p u b.val, ?_, ?_⟩
    · simp [cup, hu]
    · intro s hs hn
      have hf : K.simplex (s.take (p+2)) := K.sublist_closed (List.take_sublist _ _) hs
      have hfl : (s.take (p+2)).length = p+2 := by rw [List.length_take]; omega
      have hb : K.simplex (s.drop p) := K.sublist_closed (List.drop_sublist _ _) hs
      have hbl : (s.drop p).length = q+2 := by rw [List.length_drop]; omega
      have he := ha (s.take (p+2)) hf hfl
      change cup (p+1) a.val b.val s - cup (p+1) a'.val b.val s = delta (cup p u b.val) s
      rw [leibniz p u b.val s (by omega)]
      change a.val (s.take (p+2)) * b.val (s.drop (p+1)) -
        a'.val (s.take (p+2)) * b.val (s.drop (p+1)) =
        delta u (s.take (p+2)) * b.val (s.drop (p+1)) +
          (-1 : R)^p * (u (s.take (p+1)) * delta b.val (s.drop p))
      rw [b.property _ hb hbl, ← he]
      ring

/-- Changing the right representative gives the signed primitive (-1)^p·(a∪v). -/
theorem cup_related_right (p q : ℕ) (a : Cycle (R := R) K p)
    {b b' : Cycle (R := R) K q} (hb : Related K q b b') :
    Related K (p+q) (cupCycle K p q a b) (cupCycle K p q a b') := by
  obtain ⟨v, hv, hb⟩ := hb
  cases q with
  | zero =>
    apply related_of_agree K (p+0)
    intro s hs hn
    have hlen : (s.drop p).length = 1 := by rw [List.length_drop]; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have he := hb (s.drop p) (K.sublist_closed (List.drop_sublist _ _) hs) hlen
    rw [hx, delta_singleton, hv] at he
    change cup p a.val b.val s = cup p a.val b'.val s
    unfold cup
    rw [hx, sub_eq_zero.mp he]
  | succ q =>
    refine ⟨fun s => (-1 : R)^p * cup p a.val v s, ?_, ?_⟩
    · simp [cup, hv]
    · intro s hs hn
      have hf : K.simplex (s.take (p+2)) := K.sublist_closed (List.take_sublist _ _) hs
      have hfl : (s.take (p+2)).length = p+2 := by rw [List.length_take]; omega
      have hback : K.simplex (s.drop p) := K.sublist_closed (List.drop_sublist _ _) hs
      have hbl : (s.drop p).length = q+2 := by rw [List.length_drop]; omega
      have he := hb (s.drop p) hback hbl
      have hsign : (-1 : R)^p * (-1 : R)^p = 1 := by rw [← mul_pow]; simp
      change cup p a.val b.val s - cup p a.val b'.val s =
        delta (fun s => (-1 : R)^p * cup p a.val v s) s
      rw [delta_const_mul, leibniz p a.val v s (by omega)]
      change a.val (s.take (p+1)) * b.val (s.drop p) -
        a.val (s.take (p+1)) * b'.val (s.drop p) =
        (-1 : R)^p * (delta a.val (s.take (p+2)) * v (s.drop (p+1)) +
          (-1 : R)^p * (a.val (s.take (p+1)) * delta v (s.drop p)))
      rw [a.property _ hf hfl, ← he]
      calc
        _ = a.val (s.take (p+1)) * (b.val (s.drop p) - b'.val (s.drop p)) := by ring
        _ = ((-1 : R)^p * (-1 : R)^p) *
            (a.val (s.take (p+1)) * (b.val (s.drop p) - b'.val (s.drop p))) := by rw [hsign, one_mul]
        _ = _ := by ring

/-- **Core arbitrary-degree descent:** cup is independent of both representatives. -/
theorem cup_respects_cohomology (p q : ℕ) {a a' : Cycle (R := R) K p}
    {b b' : Cycle (R := R) K q} (ha : Related K p a a') (hb : Related K q b b') :
    Related K (p+q) (cupCycle K p q a b) (cupCycle K p q a' b') :=
  related_trans K (p+q) (cup_related_left K p q ha b) (cup_related_right K p q a' hb)

/-- **Actual quotient construction:** cup on Hᵖ × Hᑫ with every natural degree allowed. -/
def cupClass (p q : ℕ) : H (R := R) K p → H (R := R) K q → H (R := R) K (p+q) :=
  Quotient.map₂ (cupCycle K p q) (by
    intro a a' ha b b' hb
    exact cup_respects_cohomology K p q ha hb)

/-- The quotient cup evaluates to the displayed front/back formula on representatives. -/
theorem cupClass_representatives (p q : ℕ) (a : Cycle (R := R) K p) (b : Cycle (R := R) K q) :
    cupClass K p q (Quotient.mk _ a) (Quotient.mk _ b) = Quotient.mk _ (cupCycle K p q a b) := rfl

/-- The zero cycle in each natural degree. -/
def zeroCycle (n : ℕ) : Cycle (R := R) K n :=
  ⟨fun _ => 0, fun s _ _ => delta_zero s⟩

/-- Every ordinary boundary is an actual cycle, by the proved square-zero identity. -/
def boundaryCycle (n : ℕ) (u : {u : RawCochain V R // u [] = 0}) : Cycle (R := R) K n :=
  ⟨delta u.val, fun s _ _ => delta_delta u.val s⟩

/-- Actual boundaries represent zero in the supported quotient. -/
theorem class_boundary_zero (n : ℕ) (u : {u : RawCochain V R // u [] = 0}) :
    (Quotient.mk _ (boundaryCycle K n u) : H K n) = Quotient.mk _ (zeroCycle K n) := by
  apply Quotient.sound
  refine ⟨u.val, u.property, ?_⟩
  intro s _ _
  exact sub_zero _

/-- **Ordinary H⁰ check:** classes are equal exactly when their values at vertices agree. -/
theorem h0_class_eq_iff (a b : Cycle (R := R) K 0) :
    (Quotient.mk _ a : H K 0) = Quotient.mk _ b ↔
      ∀ x, K.simplex [x] → a.val [x] = b.val [x] := by
  rw [Quotient.eq]
  exact related_zero_iff K a b

end TopoAtlas.Cohomology.General
