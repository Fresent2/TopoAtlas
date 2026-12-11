import TopoAtlas.Cohomology.GradedRing

/-! A vertex map can collapse a supported edge. Extend target cochains by zero
on repeats and transport the actual differential, quotient and AW product. -/
noncomputable section
namespace TopoAtlas.Cohomology.Normalized
open TopoAtlas.Cohomology.General
variable {V W U R : Type*} [CommRing R]

/-- Cochains on nondegenerate ordered lists extended by zero to repeated lists. -/
def normalize [DecidableEq V] (c : RawCochain V R) (s : List V) : R :=
  if s.Nodup then c s else 0

theorem repeat_zero [DecidableEq V] (c : RawCochain V R) (l : List V) (x : V) (r : List V) :
    normalize c (l ++ x :: x :: r) = 0 := by
  have h : ¬ (l ++ x :: x :: r).Nodup := by
    intro h
    have := h.sublist (List.suffix_append l (x :: x :: r)).sublist
    simp at this
  simp [normalize,h]

/-- The two deletions at an adjacent repeat are equal and have opposite signs.
All other faces retain the adjacent repeat. -/
theorem delta_repeat (c : RawCochain V R) (hc : ∀ l x r, c (l ++ x :: x :: r) = 0)
    (l : List V) (x : V) (r : List V) : delta c (l ++ x :: x :: r) = 0 := by
  induction l generalizing c with
  | nil =>
    have h0 : (fun s => c (x :: x :: s)) = fun _ => (0 : R) := by
      funext s
      exact hc [] x s
    simp only [List.nil_append,delta,h0,delta_zero,sub_zero,sub_self]
  | cons y l ih =>
    change c (l ++ x :: x :: r) - delta (fun t => c (y :: t)) (l ++ x :: x :: r) = 0
    rw [hc, ih (fun t => c (y :: t)) (fun a b d => hc (y :: a) b d), sub_self]

theorem delta_on_strict [DecidableEq V] (c : RawCochain V R) (s : List V) (h : s.Nodup) :
    delta (normalize c) s = delta c s := by
  rw [delta_eq_face_sum,delta_eq_face_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [normalize, h.sublist (List.eraseIdx_sublist _ _)]

variable [LinearOrder V] [LinearOrder W] [LinearOrder U]
variable {K : OrderedComplex V} {L : OrderedComplex W} {M : OrderedComplex U}

/-- On each supported simplex the vertex list maps to an actual target simplex
or has an adjacent repetition. Applying this also to every two-vertex face
forces the vertex function to be weakly increasing along supported simplices. -/
structure FoldMap (K : OrderedComplex V) (L : OrderedComplex W) where
  vertices : V → W
  image : ∀ {s}, K.simplex s → L.simplex (s.map vertices) ∨
    ∃ l x r, s.map vertices = l ++ x :: x :: r

namespace FoldMap

def raw (f : FoldMap K L) (c : RawCochain W R) (s : List V) : R := normalize c (s.map f.vertices)

/-- The normalized pullback is a cochain map on the actual support, including collapsed faces. -/
theorem delta_raw (f : FoldMap K L) (c : RawCochain W R) {s : List V} (hs : K.simplex s) :
    delta (f.raw c) s = f.raw (delta c) s := by
  change delta (fun t => normalize c (t.map f.vertices)) s = normalize (delta c) _
  rw [delta_map]
  rcases f.image hs with h|⟨l,x,r,he⟩
  · have hn : (s.map f.vertices).Nodup := (L.ordered h).imp (fun h => ne_of_lt h)
    rw [delta_on_strict c _ hn,normalize,if_pos hn]
  · rw [he,delta_repeat _ (repeat_zero c),repeat_zero]

def pullCycle (f : FoldMap K L) (n : ℕ) (a : Cycle (R := R) L n) : Cycle (R := R) K n :=
  ⟨f.raw a.val, by
    intro s hs hn
    rw [f.delta_raw _ hs]
    unfold raw
    rcases f.image hs with h|⟨l,x,r,he⟩
    · have hd : (s.map f.vertices).Nodup := (L.ordered h).imp (fun h => ne_of_lt h)
      rw [normalize,if_pos hd]
      exact a.property _ h (by simpa using hn)
    · rw [he,repeat_zero]⟩

theorem pull_related (f : FoldMap K L) (n : ℕ) {a b : Cycle (R := R) L n}
    (h : Related L n a b) : Related K n (f.pullCycle n a) (f.pullCycle n b) := by
  obtain ⟨u,hu,hab⟩ := h
  refine ⟨f.raw u, by simp [raw,normalize,hu], ?_⟩
  intro s hs hn
  change f.raw a.val s - f.raw b.val s = delta (f.raw u) s
  rw [f.delta_raw _ hs]
  unfold raw
  rcases f.image hs with h|⟨l,x,r,he⟩
  · have hd : (s.map f.vertices).Nodup := (L.ordered h).imp (fun h => ne_of_lt h)
    simpa only [normalize,if_pos hd] using hab _ h (by simpa using hn)
  · rw [he,repeat_zero,repeat_zero,repeat_zero,sub_self]

def pullback (f : FoldMap K L) (n : ℕ) : H (R := R) L n → H (R := R) K n :=
  Quotient.map (f.pullCycle n) (fun _ _ h => f.pull_related n h)

theorem cup_repeat (a b : RawCochain W R) (p : ℕ) (l : List W) (x : W) (r : List W) :
    cup p (normalize a) (normalize b) (l ++ x :: x :: r) = 0 := by
  unfold cup
  by_cases h : p ≤ l.length
  · rw [List.drop_append_of_le_length h,repeat_zero,mul_zero]
  · have k : p+1 = l.length + ((p-l.length-1)+2) := by omega
    rw [k, List.take_append]
    simp only [List.take_of_length_le (by omega : l.length ≤ l.length + ((p-l.length-1)+2)),
      Nat.add_sub_cancel_left, List.take_succ_cons, repeat_zero, zero_mul]

/-- The overlap of front and back faces at p ensures a collapsed adjacent edge
appears in at least one factor of the cup product. -/
theorem cup_raw (f : FoldMap K L) (p : ℕ) (a b : RawCochain W R) {s : List V} (hs : K.simplex s) :
    cup p (f.raw a) (f.raw b) s = f.raw (cup p a b) s := by
  change cup p (fun t => normalize a (t.map f.vertices)) (fun t => normalize b (t.map f.vertices)) s = _
  rw [cup_map]
  unfold raw
  rcases f.image hs with h|⟨l,x,r,he⟩
  · have hd : (s.map f.vertices).Nodup := (L.ordered h).imp (fun h => ne_of_lt h)
    simp [cup,normalize,hd,hd.sublist (List.take_sublist _ _),hd.sublist (List.drop_sublist _ _)]
  · rw [he,cup_repeat,repeat_zero]

theorem cup_naturality (f : FoldMap K L) (p q : ℕ) (a : H (R := R) L p) (b : H (R := R) L q) :
    f.pullback (p+q) (cupClass L p q a b) =
      cupClass K p q (f.pullback p a) (f.pullback q b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply Quotient.sound
  apply related_of_agree K (p+q)
  intro s hs _
  exact (f.cup_raw p a.val b.val hs).symm

/-- Old strictly simplex-preserving maps embed in the larger class. -/
def ofStrict (f : ComplexMap K L) : FoldMap K L :=
  ⟨f.vertices, fun hs => Or.inl (f.preserves hs)⟩

theorem strict_agrees (f : ComplexMap K L) (n : ℕ) (a : H (R := R) L n) :
    (ofStrict f).pullback n a = f.pullback n a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply Quotient.sound
  apply related_of_agree K n
  intro s hs _
  change normalize a.val (s.map f.vertices) = a.val _
  exact if_pos ((L.ordered (f.preserves hs)).imp (fun h => ne_of_lt h))

end FoldMap
end TopoAtlas.Cohomology.Normalized
