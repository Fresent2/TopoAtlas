import TopoAtlas.Cohomology.LowDegreeCup

/-!
# Additive and scalar identities of the low-degree cup product

We construct addition and scalar multiplication on the cycle quotient types.
The identities are verified directly; a bundled `Module` instance for these
presentation-specific quotient types is deliberately left to a later API pass.
-/

namespace TopoAtlas.Cohomology.LowDegree

variable {V R : Type*} [CommRing R] [LinearOrder V] (K : ThreeSkeleton V)

/-- Sum of two one-cocycles. -/
def addCycle1 (a b : Cycle1 (R := R) K) : Cycle1 (R := R) K :=
  ⟨a.val + b.val, by
    intro i j k h
    have ha := a.property i j k h
    have hb := b.property i j k h
    calc
      delta1 (a.val + b.val) i j k = delta1 a.val i j k + delta1 b.val i j k := by
        simp only [delta1, Pi.add_apply]; ring
      _ = 0 := by rw [ha, hb]; ring⟩

/-- Sum of two two-cocycles. -/
def addCycle2 (a b : Cycle2 (R := R) K) : Cycle2 (R := R) K :=
  ⟨a.val + b.val, by
    intro i j k l h
    have ha := a.property i j k l h
    have hb := b.property i j k l h
    calc
      delta2 (a.val + b.val) i j k l = delta2 a.val i j k l + delta2 b.val i j k l := by
        simp only [delta2, Pi.add_apply]; ring
      _ = 0 := by rw [ha, hb]; ring⟩

/-- Scalar multiple of a one-cocycle. -/
def smulCycle1 (r : R) (a : Cycle1 (R := R) K) : Cycle1 (R := R) K :=
  ⟨fun i j => r * a.val i j, by
    intro i j k h
    calc
      delta1 (fun i j => r * a.val i j) i j k = r * delta1 a.val i j k := by
        simp only [delta1]; ring
      _ = 0 := by rw [a.property i j k h, mul_zero]⟩

/-- Scalar multiple of a two-cocycle. -/
def smulCycle2 (r : R) (a : Cycle2 (R := R) K) : Cycle2 (R := R) K :=
  ⟨fun i j k => r * a.val i j k, by
    intro i j k l h
    calc
      delta2 (fun i j k => r * a.val i j k) i j k l = r * delta2 a.val i j k l := by
        simp only [delta2]; ring
      _ = 0 := by rw [a.property i j k l h, mul_zero]⟩

/-- Addition respects the first cohomology relation. -/
theorem add_related1 {a a' b b' : Cycle1 (R := R) K}
    (ha : Related1 K a a') (hb : Related1 K b b') :
    Related1 K (addCycle1 K a b) (addCycle1 K a' b') := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine ⟨f + g, ?_⟩
  intro i j h
  change (a.val i j + b.val i j) - (a'.val i j + b'.val i j) = _
  calc
    _ = (a.val i j - a'.val i j) + (b.val i j - b'.val i j) := by ring
    _ = delta0 f i j + delta0 g i j := by rw [hf i j h, hg i j h]
    _ = delta0 (f + g) i j := by simp only [delta0, Pi.add_apply]; ring

/-- Addition respects the second cohomology relation. -/
theorem add_related2 {a a' b b' : Cycle2 (R := R) K}
    (ha : Related2 K a a') (hb : Related2 K b b') :
    Related2 K (addCycle2 K a b) (addCycle2 K a' b') := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine ⟨f + g, ?_⟩
  intro i j k h
  change (a.val i j k + b.val i j k) - (a'.val i j k + b'.val i j k) = _
  calc
    _ = (a.val i j k - a'.val i j k) + (b.val i j k - b'.val i j k) := by ring
    _ = delta1 f i j k + delta1 g i j k := by rw [hf i j k h, hg i j k h]
    _ = delta1 (f + g) i j k := by simp only [delta1, Pi.add_apply]; ring

/-- Scalar multiplication respects the first cohomology relation. -/
theorem smul_related1 (r : R) {a b : Cycle1 (R := R) K} (h : Related1 K a b) :
    Related1 K (smulCycle1 K r a) (smulCycle1 K r b) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => r * f i, ?_⟩
  intro i j he
  change r * a.val i j - r * b.val i j = _
  calc
    _ = r * (a.val i j - b.val i j) := by ring
    _ = r * delta0 f i j := by rw [hf i j he]
    _ = delta0 (fun i => r * f i) i j := by simp only [delta0]; ring

/-- Scalar multiplication respects the second cohomology relation. -/
theorem smul_related2 (r : R) {a b : Cycle2 (R := R) K} (h : Related2 K a b) :
    Related2 K (smulCycle2 K r a) (smulCycle2 K r b) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i j => r * f i j, ?_⟩
  intro i j k he
  change r * a.val i j k - r * b.val i j k = _
  calc
    _ = r * (a.val i j k - b.val i j k) := by ring
    _ = r * delta1 f i j k := by rw [hf i j k he]
    _ = delta1 (fun i j => r * f i j) i j k := by simp only [delta1]; ring

/-- Well-defined sum of first cohomology classes. -/
def addH1 : H1 (R := R) K → H1 (R := R) K → H1 (R := R) K :=
  Quotient.map₂ (addCycle1 K) (by
    intro a a' ha b b' hb
    exact add_related1 K ha hb)
/-- Well-defined sum of second cohomology classes. -/
def addH2 : H2 (R := R) K → H2 (R := R) K → H2 (R := R) K :=
  Quotient.map₂ (addCycle2 K) (by
    intro a a' ha b b' hb
    exact add_related2 K ha hb)
/-- Well-defined scalar multiplication on first cohomology. -/
def smulH1 (r : R) : H1 (R := R) K → H1 (R := R) K :=
  Quotient.map (smulCycle1 K r) (fun _ _ h => smul_related1 K r h)
/-- Well-defined scalar multiplication on second cohomology. -/
def smulH2 (r : R) : H2 (R := R) K → H2 (R := R) K :=
  Quotient.map (smulCycle2 K r) (fun _ _ h => smul_related2 K r h)

/-- Cup is additive in the first cohomology class. -/
theorem cup_add_left (a b c : H1 (R := R) K) :
    cupClass K (addH1 K a b) c = addH2 K (cupClass K a c) (cupClass K b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  apply congrArg (Quotient.mk (setoid2 K))
  apply Subtype.ext
  funext i j k
  change (a.val i j + b.val i j) * c.val j k = a.val i j * c.val j k + b.val i j * c.val j k
  ring

/-- Cup is additive in the second cohomology class. -/
theorem cup_add_right (a b c : H1 (R := R) K) :
    cupClass K a (addH1 K b c) = addH2 K (cupClass K a b) (cupClass K a c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  apply congrArg (Quotient.mk (setoid2 K))
  apply Subtype.ext
  funext i j k
  change a.val i j * (b.val j k + c.val j k) = a.val i j * b.val j k + a.val i j * c.val j k
  ring

/-- Cup is homogeneous in its first variable. -/
theorem cup_smul_left (r : R) (a b : H1 (R := R) K) :
    cupClass K (smulH1 K r a) b = smulH2 K r (cupClass K a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply congrArg (Quotient.mk (setoid2 K))
  apply Subtype.ext
  funext i j k
  change (r * a.val i j) * b.val j k = r * (a.val i j * b.val j k)
  ring

/-- Cup is homogeneous in its second variable. -/
theorem cup_smul_right (r : R) (a b : H1 (R := R) K) :
    cupClass K a (smulH1 K r b) = smulH2 K r (cupClass K a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply congrArg (Quotient.mk (setoid2 K))
  apply Subtype.ext
  funext i j k
  change a.val i j * (r * b.val j k) = r * (a.val i j * b.val j k)
  ring

/-- The two `(1,1)` cups differ by the graded sign and an explicit coboundary. -/
theorem cup_skew_related (a b : Cycle1 (R := R) K) :
    Related2 K (cupCycle K a b) (smulCycle2 K (-1) (cupCycle K b a)) := by
  refine ⟨fun i j => -(a.val i j * b.val i j), ?_⟩
  intro i j k h
  have ha := a.property i j k h
  have hb := b.property i j k h
  dsimp [delta1] at ha hb
  have haik : a.val i k = a.val j k + a.val i j := by
    apply sub_eq_zero.mp
    calc
      a.val i k - (a.val j k + a.val i j) = -(a.val j k - a.val i k + a.val i j) := by ring
      _ = 0 := by rw [ha, neg_zero]
  have hbik : b.val i k = b.val j k + b.val i j := by
    apply sub_eq_zero.mp
    calc
      b.val i k - (b.val j k + b.val i j) = -(b.val j k - b.val i k + b.val i j) := by ring
      _ = 0 := by rw [hb, neg_zero]
  change a.val i j * b.val j k - (-1) * (b.val i j * a.val j k) = _
  simp only [delta1]
  rw [haik, hbik]
  ring

/-- Graded commutativity in degree one: `[a]∪[b] = -([b]∪[a])`. -/
theorem cup_skew_commutative (a b : H1 (R := R) K) :
    cupClass K a b = smulH2 K (-1) (cupClass K b a) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply Quotient.sound
  exact cup_skew_related K a b

end TopoAtlas.Cohomology.LowDegree
