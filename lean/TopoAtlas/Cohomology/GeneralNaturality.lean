import TopoAtlas.Cohomology.GeneralOperations

/-!
# Naturality under nondegenerate ordered simplicial maps

A map must send each actual ordered simplex list to an actual ordered list.
Because the target lists are strictly ordered, this hypothesis excludes
collapsing two vertices of one simplex. No theorem here silently extends
this restricted simplicial naturality to arbitrary continuous maps.
-/

namespace TopoAtlas.Cohomology.General

variable {V W U R : Type*} [CommRing R]

/-- Pullback along a vertex map commutes with the actual alternating differential. -/
theorem delta_map (f : V → W) (a : RawCochain W R) (s : List V) :
    delta (fun t => a (t.map f)) s = delta a (s.map f) := by
  induction s generalizing a with
  | nil => rfl
  | cons x s ih =>
    simp only [delta, List.map_cons]
    rw [ih (fun t => a (f x :: t))]

/-- Pullback commutes with the front/back cup formula in every degree. -/
theorem cup_map (f : V → W) (p : ℕ) (a b : RawCochain W R) (s : List V) :
    cup p (fun t => a (t.map f)) (fun t => b (t.map f)) s = cup p a b (s.map f) := by
  simp only [cup, List.map_take, List.map_drop]

variable [LinearOrder V] [LinearOrder W] [LinearOrder U]

/-- A vertex map preserving the actual ordered simplex lists. -/
structure ComplexMap (K : OrderedComplex V) (L : OrderedComplex W) where
  vertices : V → W
  preserves : ∀ {s}, K.simplex s → L.simplex (s.map vertices)

namespace ComplexMap

variable {K : OrderedComplex V} {L : OrderedComplex W} {M : OrderedComplex U}

/-- The identity ordered simplicial map. -/
def id (K : OrderedComplex V) : ComplexMap K K where
  vertices x := x
  preserves h := by simpa using h

/-- Composition preserves actual ordered simplex lists. -/
def comp (g : ComplexMap L M) (f : ComplexMap K L) : ComplexMap K M where
  vertices x := g.vertices (f.vertices x)
  preserves h := by simpa only [List.map_map] using g.preserves (f.preserves h)

/-- Pullback of a degree-n cycle. -/
def pullbackCycle (f : ComplexMap K L) (n : ℕ) (a : Cycle (R := R) L n) : Cycle (R := R) K n :=
  ⟨fun s => a.val (s.map f.vertices), by
    intro s hs hn
    rw [delta_map]
    exact a.property _ (f.preserves hs) (by simpa only [List.length_map] using hn)⟩

/-- Pullback preserves the ordinary supported boundary relation. -/
theorem pullback_related (f : ComplexMap K L) (n : ℕ) {a b : Cycle (R := R) L n}
    (h : Related L n a b) : Related K n (f.pullbackCycle n a) (f.pullbackCycle n b) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨fun s => u (s.map f.vertices), ?_, ?_⟩
  · simpa only [List.map_nil] using hu
  · intro s hs hn
    change a.val (s.map f.vertices) - b.val (s.map f.vertices) = _
    rw [delta_map]
    exact h _ (f.preserves hs) (by simpa only [List.length_map] using hn)

/-- The actual contravariant map on every cohomology quotient. -/
def pullback (f : ComplexMap K L) (n : ℕ) : H (R := R) L n → H (R := R) K n :=
  Quotient.map (f.pullbackCycle n) (fun _ _ h => f.pullback_related n h)

/-- **Arbitrary-degree naturality:** ordered simplicial pullback preserves cup. -/
theorem cup_naturality (f : ComplexMap K L) (p q : ℕ)
    (a : H (R := R) L p) (b : H (R := R) L q) :
    f.pullback (p+q) (cupClass L p q a b) = cupClass K p q (f.pullback p a) (f.pullback q b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply Quotient.sound
  apply related_of_agree K (p+q)
  intro s _ _
  exact (cup_map f.vertices p a.val b.val s).symm

/-- Pullback by the identity is the identity on each degree. -/
theorem pullback_id (n : ℕ) (a : H (R := R) K n) : (id K).pullback n a = a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply Quotient.sound
  apply related_of_agree K n
  intro s _ _
  change a.val (s.map (fun x => x)) = a.val s
  simp

/-- Pullback is contravariantly functorial. -/
theorem pullback_comp (g : ComplexMap L M) (f : ComplexMap K L) (n : ℕ) (a : H (R := R) M n) :
    (comp g f).pullback n a = f.pullback n (g.pullback n a) := by
  refine Quotient.inductionOn a ?_
  intro a
  apply Quotient.sound
  apply related_of_agree K n
  intro s _ _
  change a.val (s.map (fun x => g.vertices (f.vertices x))) = a.val ((s.map f.vertices).map g.vertices)
  rw [List.map_map]
  rfl

end ComplexMap

end TopoAtlas.Cohomology.General
