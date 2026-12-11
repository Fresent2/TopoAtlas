import TopoAtlas.Cohomology.NormalizedPullback

/-! Explicit comparison between the strict ordered model and its simplicial
degeneracy completion with normalized cochains. All degrees, ordinary H⁰. -/
namespace TopoAtlas.Cohomology.Normalized
open TopoAtlas.Cohomology.General
variable {V R : Type*} [LinearOrder V] [CommRing R] (K : OrderedComplex V)

/-- Start with the supported strict simplex lists and close under the actual degeneracies. -/
inductive WeakSimplex : List V → Prop where
  | strict {s} : K.simplex s → WeakSimplex s
  | duplicate (l : List V) (x : V) (r : List V) :
      WeakSimplex (l ++ x :: r) → WeakSimplex (l ++ x :: x :: r)

def Vanishes (c : RawCochain V R) := ∀ l x r, c (l ++ x :: x :: r) = 0

/-- Normalized cocycles vanish on degenerate lists and are closed on the entire completion. -/
def NCycle (n : ℕ) := {c : RawCochain V R // Vanishes c ∧
    ∀ s, WeakSimplex K s → s.length = n+2 → delta c s = 0}

/-- A normalized witness realizes a coboundary on all weak simplices of the required degree. -/
def NRelated (n : ℕ) (a b : NCycle (R := R) K n) := ∃ u : RawCochain V R,
    u [] = 0 ∧ Vanishes u ∧ ∀ s, WeakSimplex K s → s.length = n+1 → a.val s - b.val s = delta u s

def nSetoid (n : ℕ) : Setoid (NCycle (R := R) K n) where
  r := NRelated K n
  iseqv := ⟨fun a => ⟨fun _ => 0,rfl,fun _ _ _ => rfl,fun s _ _ => by rw [sub_self,delta_zero]⟩,
    by
      rintro a b ⟨u,hu,hv,h⟩
      refine ⟨fun s => -u s, by change -u [] = 0; simp [hu],fun l x r => by simp [hv l x r],?_⟩
      intro s hs hn
      rw [delta_neg,← h s hs hn]
      ring,
    by
      rintro a b c ⟨u,hu,hv,h⟩ ⟨w,hw,hwv,hh⟩
      refine ⟨fun s => u s + w s,by change u [] + w [] = 0; simp [hu,hw],fun l x r => by simp [hv l x r,hwv l x r],?_⟩
      intro s hs hn
      rw [delta_add,← h s hs hn,← hh s hs hn]
      ring⟩

abbrev NormalizedH (n : ℕ) := Quotient (nSetoid (R := R) K n)

def forget (n : ℕ) (a : NCycle (R := R) K n) : Cycle (R := R) K n :=
  ⟨a.val,fun s hs hn => a.property.2 s (.strict hs) hn⟩

def extend (n : ℕ) (a : Cycle (R := R) K n) : NCycle (R := R) K n :=
  ⟨normalize a.val,repeat_zero _,by
    intro s hs hn
    cases hs with
    | strict h => rw [delta_on_strict _ _ ((K.ordered h).imp (fun h => ne_of_lt h))]; exact a.property _ h hn
    | duplicate l x r _ => exact delta_repeat _ (repeat_zero _) l x r⟩

theorem extend_related (n : ℕ) {a b : Cycle (R := R) K n} (h : Related K n a b) :
    NRelated K n (extend K n a) (extend K n b) := by
  obtain ⟨u,hu,h⟩ := h
  refine ⟨normalize u,by simp [normalize,hu],repeat_zero _,?_⟩
  intro s hs hn
  change normalize a.val s - normalize b.val s = delta (normalize u) s
  cases hs with
  | strict hs =>
    have hd : s.Nodup := (K.ordered hs).imp (fun h => ne_of_lt h)
    rw [delta_on_strict _ _ hd]
    simpa only [normalize,if_pos hd] using h s hs hn
  | duplicate l x r hp => rw [repeat_zero,repeat_zero,delta_repeat _ (repeat_zero _),sub_self]

theorem forget_related (n : ℕ) {a b : NCycle (R := R) K n} (h : NRelated K n a b) :
    Related K n (forget K n a) (forget K n b) := by
  obtain ⟨u,hu,_,h⟩ := h
  exact ⟨u,hu,fun s hs hn => h s (.strict hs) hn⟩

/-- Extension by zero and restriction are inverse on the genuine cycle/boundary quotients. -/
def comparison (n : ℕ) : H (R := R) K n ≃ NormalizedH (R := R) K n where
  toFun := Quotient.map (extend K n) (fun _ _ h => extend_related K n h)
  invFun := Quotient.map (forget K n) (fun _ _ h => forget_related K n h)
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    apply Quotient.sound
    apply related_of_agree K n
    intro s hs _
    change normalize a.val s = a.val s
    exact if_pos ((K.ordered hs).imp (fun h => ne_of_lt h))
  right_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    apply Quotient.sound
    refine ⟨fun _ => 0,rfl,fun _ _ _ => rfl,?_⟩
    intro s hs _
    change normalize a.val s - a.val s = delta (fun _ => 0) s
    rw [delta_zero,sub_eq_zero]
    cases hs with
    | strict hs => exact if_pos ((K.ordered hs).imp (fun h => ne_of_lt h))
    | duplicate l x r _ => rw [repeat_zero,a.property.1 l x r]

end TopoAtlas.Cohomology.Normalized
