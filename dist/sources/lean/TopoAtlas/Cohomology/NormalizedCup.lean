import TopoAtlas.Cohomology.DegenerateComparison

/-! The actual front/back cup formula on the degeneracy completion and its compatibility
with restriction and extension by zero. -/
namespace TopoAtlas.Cohomology.Normalized
open TopoAtlas.Cohomology.General
variable {V R : Type*} [LinearOrder V] [CommRing R] (K : OrderedComplex V)

omit [LinearOrder V] in
/-- On every repeated adjacent pair at least one factor of a front/back split vanishes. -/
theorem cup_vanishes (p : ℕ) {a b : RawCochain V R} (ha : Vanishes a) (hb : Vanishes b) :
    Vanishes (cup p a b) := by
  intro l x r
  unfold cup
  by_cases h : p ≤ l.length
  · rw [List.drop_append_of_le_length h,hb,mul_zero]
  · have k : p+1 = l.length + ((p-l.length-1)+2) := by omega
    rw [k,List.take_append]
    simp only [List.take_of_length_le (by omega : l.length ≤ l.length + ((p-l.length-1)+2)),
      Nat.add_sub_cancel_left, List.take_succ_cons]
    rw [ha l x _, zero_mul]

def normalizedCupCycle (p q : ℕ) (a : NCycle (R := R) K p) (b : NCycle (R := R) K q) :
    NCycle (R := R) K (p+q) :=
  ⟨cup p a.val b.val,cup_vanishes p a.property.1 b.property.1,by
    intro s hs hn
    cases hs with
    | strict hs => exact (cupCycle K p q (forget K p a) (forget K q b)).property s hs hn
    | duplicate l x r _ => exact delta_repeat _ (cup_vanishes p a.property.1 b.property.1) l x r⟩

theorem related_iff_restriction (n : ℕ) (a b : NCycle (R := R) K n) :
    NRelated K n a b ↔ Related K n (forget K n a) (forget K n b) := by
  refine ⟨forget_related K n,?_⟩
  rintro ⟨u,hu,h⟩
  refine ⟨normalize u,by simp [normalize,hu],repeat_zero _,?_⟩
  intro s hs hn
  cases hs with
  | strict hs =>
    rw [delta_on_strict _ _ ((K.ordered hs).imp (fun h => ne_of_lt h))]
    exact h _ hs hn
  | duplicate l x r hp =>
    rw [a.property.1,b.property.1,sub_self,delta_repeat _ (repeat_zero _)]

/-- Quotient descent of the front/back product defined on normalized cocycles themselves. -/
def normalizedCup (p q : ℕ) : NormalizedH (R := R) K p → NormalizedH (R := R) K q → NormalizedH (R := R) K (p+q) :=
  Quotient.map₂ (normalizedCupCycle K p q) (by
    intro a a' ha b b' hb
    apply (related_iff_restriction K _ _ _).mpr
    exact cup_respects_cohomology K p q (forget_related K p ha) (forget_related K q hb))

theorem restriction_cup (p q : ℕ) (a : NormalizedH (R := R) K p) (b : NormalizedH (R := R) K q) :
    (comparison K (p+q)).symm (normalizedCup K p q a b) =
    cupClass K p q ((comparison K p).symm a) ((comparison K q).symm b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  rfl

/-- A comparison of products on the actual quotient types in all bidegrees. -/
theorem comparison_cup (p q : ℕ) (a : H (R := R) K p) (b : H (R := R) K q) :
    comparison K (p+q) (cupClass K p q a b) =
    normalizedCup K p q (comparison K p a) (comparison K q b) := by
  apply (comparison K (p+q)).symm.injective
  rw [Equiv.symm_apply_apply,restriction_cup,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end TopoAtlas.Cohomology.Normalized
