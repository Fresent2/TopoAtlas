import TopoAtlas.Cohomology.GeneralCohomology

/-!
# Operations on the supported graded cohomology family

Addition, scalar multiplication and degree reindexing are constructed on the
actual quotient types. The general cup product is bilinear, associative and
unital. This is an explicitly indexed API; it is not packaged as a single
bundled direct-sum graded ring instance.
-/

namespace TopoAtlas.Cohomology.General

variable {V R : Type*} [LinearOrder V] [CommRing R] (K : OrderedComplex V)

/-- Pointwise addition preserves degree-n cycles. -/
def addCycle (n : ℕ) (a b : Cycle (R := R) K n) : Cycle (R := R) K n :=
  ⟨fun s => a.val s + b.val s, by
    intro s hs hn
    rw [delta_add, a.property s hs hn, b.property s hs hn, add_zero]⟩

/-- Scalar multiplication preserves degree-n cycles. -/
def smulCycle (n : ℕ) (r : R) (a : Cycle (R := R) K n) : Cycle (R := R) K n :=
  ⟨fun s => r * a.val s, by
    intro s hs hn
    rw [delta_const_mul, a.property s hs hn, mul_zero]⟩

/-- Addition preserves the supported boundary relation. -/
theorem add_related (n : ℕ) {a a' b b' : Cycle (R := R) K n}
    (ha : Related K n a a') (hb : Related K n b b') :
    Related K n (addCycle K n a b) (addCycle K n a' b') := by
  obtain ⟨u, hu, ha⟩ := ha
  obtain ⟨v, hv, hb⟩ := hb
  refine ⟨fun s => u s + v s, by change u [] + v [] = 0; rw [hu, hv, add_zero], ?_⟩
  intro s hs hn
  change (a.val s + b.val s) - (a'.val s + b'.val s) = _
  rw [delta_add, ← ha s hs hn, ← hb s hs hn]
  ring

/-- Scalar multiplication preserves the supported boundary relation. -/
theorem smul_related (n : ℕ) (r : R) {a b : Cycle (R := R) K n} (h : Related K n a b) :
    Related K n (smulCycle K n r a) (smulCycle K n r b) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨fun s => r * u s, by change r * u [] = 0; rw [hu, mul_zero], ?_⟩
  intro s hs hn
  change r * a.val s - r * b.val s = _
  rw [delta_const_mul, ← h s hs hn]
  ring

/-- Actual quotient addition in each degree. -/
def addClass (n : ℕ) : H (R := R) K n → H (R := R) K n → H (R := R) K n :=
  Quotient.map₂ (addCycle K n) (by intro a a' ha b b' hb; exact add_related K n ha hb)

/-- Actual quotient scalar multiplication in each degree. -/
def smulClass (n : ℕ) (r : R) : H (R := R) K n → H (R := R) K n :=
  Quotient.map (smulCycle K n r) (fun _ _ h => smul_related K n r h)

/-- Cup is additive in the left argument in every pair of degrees. -/
theorem cup_add_left (p q : ℕ) (a a' : H (R := R) K p) (b : H (R := R) K q) :
    cupClass K p q (addClass K p a a') b =
      addClass K (p+q) (cupClass K p q a b) (cupClass K p q a' b) := by
  refine Quotient.inductionOn₃ a a' b ?_
  intro a a' b
  apply congrArg (Quotient.mk (cycleSetoid K (p+q)))
  apply Subtype.ext
  funext s
  change (a.val (s.take (p+1)) + a'.val (s.take (p+1))) * b.val (s.drop p) = _
  change _ = a.val (s.take (p+1)) * b.val (s.drop p) + a'.val (s.take (p+1)) * b.val (s.drop p)
  ring

/-- Cup is additive in the right argument in every pair of degrees. -/
theorem cup_add_right (p q : ℕ) (a : H (R := R) K p) (b b' : H (R := R) K q) :
    cupClass K p q a (addClass K q b b') =
      addClass K (p+q) (cupClass K p q a b) (cupClass K p q a b') := by
  refine Quotient.inductionOn₃ a b b' ?_
  intro a b b'
  apply congrArg (Quotient.mk (cycleSetoid K (p+q)))
  apply Subtype.ext
  funext s
  change a.val (s.take (p+1)) * (b.val (s.drop p) + b'.val (s.drop p)) = _
  change _ = a.val (s.take (p+1)) * b.val (s.drop p) + a.val (s.take (p+1)) * b'.val (s.drop p)
  ring

/-- Cup is homogeneous in the left argument in arbitrary degrees. -/
theorem cup_smul_left (p q : ℕ) (r : R) (a : H (R := R) K p) (b : H (R := R) K q) :
    cupClass K p q (smulClass K p r a) b = smulClass K (p+q) r (cupClass K p q a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply congrArg (Quotient.mk (cycleSetoid K (p+q)))
  apply Subtype.ext
  funext s
  change (r * a.val (s.take (p+1))) * b.val (s.drop p) = r * (a.val (s.take (p+1)) * b.val (s.drop p))
  ring

/-- Cup is homogeneous in the right argument in arbitrary degrees. -/
theorem cup_smul_right (p q : ℕ) (r : R) (a : H (R := R) K p) (b : H (R := R) K q) :
    cupClass K p q a (smulClass K q r b) = smulClass K (p+q) r (cupClass K p q a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply congrArg (Quotient.mk (cycleSetoid K (p+q)))
  apply Subtype.ext
  funext s
  change a.val (s.take (p+1)) * (r * b.val (s.drop p)) = r * (a.val (s.take (p+1)) * b.val (s.drop p))
  ring

/-- Reindex a cycle along equality of its natural degree without changing its values. -/
def reindexCycle {m n : ℕ} (h : m = n) (a : Cycle (R := R) K m) : Cycle (R := R) K n :=
  ⟨a.val, fun s hs hn => a.property s hs (by simpa only [h] using hn)⟩

/-- Reindex cohomology along equality of degrees. -/
def reindex {m n : ℕ} (h : m = n) : H (R := R) K m → H (R := R) K n :=
  Quotient.map (reindexCycle K h) (by
    rintro a b ⟨u, hu, hab⟩
    refine ⟨u, hu, ?_⟩
    intro s hs hn
    exact hab s hs (by simpa only [h] using hn))

/-- **Arbitrary-degree associativity on actual cohomology classes.** -/
theorem cupClass_associative (p q r : ℕ)
    (a : H (R := R) K p) (b : H (R := R) K q) (c : H (R := R) K r) :
    reindex K (Nat.add_assoc p q r) (cupClass K (p+q) r (cupClass K p q a b) c) =
      cupClass K p (q+r) a (cupClass K q r b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  apply Quotient.sound
  apply related_of_agree K (p+(q+r))
  intro s _ _
  exact cup_associative p q a.val b.val c.val s

/-- The constant one vertex cochain is a degree-zero cycle. -/
def unitCycle : Cycle (R := R) K 0 :=
  ⟨fun _ => 1, by
    intro s _ hn
    cases s with
    | nil => simp at hn
    | cons x s =>
      cases s with
      | nil => simp at hn
      | cons y s =>
        have hs : s = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn; omega)
        subst s
        simp [delta]⟩

/-- The ordinary degree-zero unit class. -/
def unitClass : H (R := R) K 0 := Quotient.mk _ (unitCycle K)

/-- The degree-zero unit is a left unit for every cup degree. -/
theorem cup_unit_left (n : ℕ) (a : H (R := R) K n) :
    reindex K (Nat.zero_add n) (cupClass K 0 n (unitClass K) a) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply Quotient.sound
  apply related_of_agree K n
  intro s _ _
  change 1 * a.val (s.drop 0) = a.val s
  simp

/-- The degree-zero unit is a right unit for every cup degree. -/
theorem cup_unit_right (n : ℕ) (a : H (R := R) K n) :
    reindex K (Nat.add_zero n) (cupClass K n 0 a (unitClass K)) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply Quotient.sound
  apply related_of_agree K n
  intro s _ hn
  change a.val (s.take (n+1)) * 1 = a.val s
  rw [← hn, List.take_length, mul_one]

/-- A nonempty complex over a nonzero ring has a nonzero ordinary H⁰ unit. -/
theorem unitClass_nonzero [Nontrivial R] (x : V) (hx : K.simplex [x]) :
    unitClass (R := R) K ≠ Quotient.mk _ (zeroCycle K 0) := by
  intro h
  have he := (h0_class_eq_iff K (unitCycle K) (zeroCycle K 0)).mp h x hx
  exact one_ne_zero he

end TopoAtlas.Cohomology.General
