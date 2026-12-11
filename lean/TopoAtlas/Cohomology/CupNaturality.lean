import TopoAtlas.Cohomology.LowDegreeCup

/-!
# Naturality of the constructed low-degree cup product

The map on vertices need only preserve the admitted ordered simplices. This
module proves contravariance on quotient classes and compatibility with cup.
-/

namespace TopoAtlas.Cohomology.LowDegree

variable {V W U R : Type*} [CommRing R]
variable [LinearOrder V] [LinearOrder W] [LinearOrder U]
variable (K : ThreeSkeleton V) (L : ThreeSkeleton W) (M : ThreeSkeleton U)

/-- A map of the actual admitted ordered simplices. -/
structure SkeletonMap where
  vertices : V → W
  map_edge : ∀ {i j}, K.edge i j → L.edge (vertices i) (vertices j)
  map_triangle : ∀ {i j k}, K.triangle i j k →
    L.triangle (vertices i) (vertices j) (vertices k)
  map_tetrahedron : ∀ {i j k l}, K.tetrahedron i j k l →
    L.tetrahedron (vertices i) (vertices j) (vertices k) (vertices l)

namespace SkeletonMap

variable {K L M}

/-- Identity map of simplex data. -/
def id (K : ThreeSkeleton V) : SkeletonMap K K where
  vertices := fun x => x
  map_edge h := h
  map_triangle h := h
  map_tetrahedron h := h

/-- Composition of simplex maps. -/
def comp (g : SkeletonMap L M) (f : SkeletonMap K L) : SkeletonMap K M where
  vertices := g.vertices ∘ f.vertices
  map_edge h := g.map_edge (f.map_edge h)
  map_triangle h := g.map_triangle (f.map_triangle h)
  map_tetrahedron h := g.map_tetrahedron (f.map_tetrahedron h)

/-- Pull back a one-cocycle along a simplicial vertex map. -/
def pullbackCycle1 (f : SkeletonMap K L) (a : Cycle1 (R := R) L) : Cycle1 (R := R) K :=
  ⟨fun i j => a.val (f.vertices i) (f.vertices j), by
    intro i j k h
    exact a.property _ _ _ (f.map_triangle h)⟩

/-- Pull back a two-cocycle along a simplicial vertex map. -/
def pullbackCycle2 (f : SkeletonMap K L) (a : Cycle2 (R := R) L) : Cycle2 (R := R) K :=
  ⟨fun i j k => a.val (f.vertices i) (f.vertices j) (f.vertices k), by
    intro i j k l h
    exact a.property _ _ _ _ (f.map_tetrahedron h)⟩

/-- Pullback preserves the degree-one cohomology relation. -/
theorem pullback_related1 (f : SkeletonMap K L) {a b : Cycle1 (R := R) L}
    (h : Related1 L a b) : Related1 K (f.pullbackCycle1 a) (f.pullbackCycle1 b) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u ∘ f.vertices, ?_⟩
  intro i j he
  exact hu _ _ (f.map_edge he)

/-- Pullback preserves the degree-two cohomology relation. -/
theorem pullback_related2 (f : SkeletonMap K L) {a b : Cycle2 (R := R) L}
    (h : Related2 L a b) : Related2 K (f.pullbackCycle2 a) (f.pullbackCycle2 b) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun i j => u (f.vertices i) (f.vertices j), ?_⟩
  intro i j k he
  exact hu _ _ _ (f.map_triangle he)

/-- The induced pullback on first cohomology is actually constructed. -/
def pullbackH1 (f : SkeletonMap K L) : H1 (R := R) L → H1 (R := R) K :=
  Quotient.map f.pullbackCycle1 (fun _ _ h => f.pullback_related1 h)

/-- The induced pullback on second cohomology is actually constructed. -/
def pullbackH2 (f : SkeletonMap K L) : H2 (R := R) L → H2 (R := R) K :=
  Quotient.map f.pullbackCycle2 (fun _ _ h => f.pullback_related2 h)

/-- Pullback commutes with the Alexander–Whitney product on cycle representatives. -/
theorem pullback_cup_cycle (f : SkeletonMap K L) (a b : Cycle1 (R := R) L) :
    f.pullbackCycle2 (cupCycle L a b) = cupCycle K (f.pullbackCycle1 a) (f.pullbackCycle1 b) := rfl

/-- **Naturality:** the constructed cup product commutes with simplicial pullback. -/
theorem cup_naturality (f : SkeletonMap K L) (a b : H1 (R := R) L) :
    f.pullbackH2 (cupClass L a b) = cupClass K (f.pullbackH1 a) (f.pullbackH1 b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  rfl

/-- Pullback of the identity is the identity on first cohomology. -/
theorem pullbackH1_id (a : H1 (R := R) K) : (id K).pullbackH1 a = a := by
  refine Quotient.inductionOn a ?_
  intro a
  rfl

/-- Pullback reverses composition on first cohomology. -/
theorem pullbackH1_comp (g : SkeletonMap L M) (f : SkeletonMap K L)
    (a : H1 (R := R) M) : (g.comp f).pullbackH1 a = f.pullbackH1 (g.pullbackH1 a) := by
  refine Quotient.inductionOn a ?_
  intro a
  rfl

/-- Pullback reverses composition on second cohomology. -/
theorem pullbackH2_comp (g : SkeletonMap L M) (f : SkeletonMap K L)
    (a : H2 (R := R) M) : (g.comp f).pullbackH2 a = f.pullbackH2 (g.pullbackH2 a) := by
  refine Quotient.inductionOn a ?_
  intro a
  rfl

end SkeletonMap
end TopoAtlas.Cohomology.LowDegree
