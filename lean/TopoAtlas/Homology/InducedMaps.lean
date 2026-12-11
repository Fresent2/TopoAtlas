import TopoAtlas.Foundations.ChainComplex

/-!
# Chain maps and homotopy invariance in the middle degree

All maps are genuine linear maps. The induced map is constructed on the
quotient, rather than postulated as an additional field.
-/

namespace TopoAtlas
namespace ThreeTerm

variable {R : Type*} [Ring R]
variable {C₂ C₁ C₀ D₂ D₁ D₀ E₂ E₁ E₀ : Type*}
variable [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₀] [Module R C₀]
variable [AddCommGroup D₂] [Module R D₂] [AddCommGroup D₁] [Module R D₁]
variable [AddCommGroup D₀] [Module R D₀]
variable [AddCommGroup E₂] [Module R E₂] [AddCommGroup E₁] [Module R E₁]
variable [AddCommGroup E₀] [Module R E₀]
variable {C : ThreeTerm R C₂ C₁ C₀} {D : ThreeTerm R D₂ D₁ D₀}
variable {E : ThreeTerm R E₂ E₁ E₀}

/-- A chain map between three-term complexes. -/
structure ChainMap (C : ThreeTerm R C₂ C₁ C₀) (D : ThreeTerm R D₂ D₁ D₀) where
  f₂ : C₂ →ₗ[R] D₂
  f₁ : C₁ →ₗ[R] D₁
  f₀ : C₀ →ₗ[R] D₀
  comm₂ : f₁.comp C.d₂ = D.d₂.comp f₂
  comm₁ : f₀.comp C.d₁ = D.d₁.comp f₁

namespace ChainMap

/-- The identity chain map. -/
def id (C : ThreeTerm R C₂ C₁ C₀) : ChainMap C C where
  f₂ := LinearMap.id
  f₁ := LinearMap.id
  f₀ := LinearMap.id
  comm₂ := by simp
  comm₁ := by simp

/-- Composition of chain maps. -/
def comp (g : ChainMap D E) (f : ChainMap C D) : ChainMap C E where
  f₂ := g.f₂.comp f.f₂
  f₁ := g.f₁.comp f.f₁
  f₀ := g.f₀.comp f.f₀
  comm₂ := by
    ext x
    change g.f₁ (f.f₁ (C.d₂ x)) = E.d₂ (g.f₂ (f.f₂ x))
    have hf := LinearMap.congr_fun f.comm₂ x
    have hg := LinearMap.congr_fun g.comm₂ (f.f₂ x)
    simp only [LinearMap.comp_apply] at hf hg
    rw [hf, hg]
  comm₁ := by
    ext x
    change g.f₀ (f.f₀ (C.d₁ x)) = E.d₁ (g.f₁ (f.f₁ x))
    have hf := LinearMap.congr_fun f.comm₁ x
    have hg := LinearMap.congr_fun g.comm₁ (f.f₁ x)
    simp only [LinearMap.comp_apply] at hf hg
    rw [hf, hg]

/-- A chain map sends cycles to cycles. -/
theorem map_cycle (f : ChainMap C D) (z : C₁) (hz : z ∈ C.cycles) :
    f.f₁ z ∈ D.cycles := by
  change D.d₁ (f.f₁ z) = 0
  have hf := LinearMap.congr_fun f.comm₁ z
  simp only [LinearMap.comp_apply] at hf
  rw [← hf]
  rw [hz, map_zero]

/-- A chain map sends boundaries to boundaries. -/
theorem map_boundary (f : ChainMap C D) (z : C₁) (hz : z ∈ C.boundaries) :
    f.f₁ z ∈ D.boundaries := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨f.f₂ x, (LinearMap.congr_fun f.comm₂ x).symm⟩

/-- Restrict the middle component of a chain map to cycles. -/
def cycleMap (f : ChainMap C D) : C.cycles →ₗ[R] D.cycles where
  toFun z := ⟨f.f₁ z, f.map_cycle z z.property⟩
  map_add' x y := Subtype.ext (map_add f.f₁ (x : C₁) (y : C₁))
  map_smul' r x := Subtype.ext (map_smul f.f₁ r (x : C₁))

/-- The restriction respects the boundary submodules. -/
theorem cycleMap_boundaries (f : ChainMap C D) :
    C.boundaryInCycles ≤ D.boundaryInCycles.comap f.cycleMap := by
  intro z hz
  exact f.map_boundary z hz

/-- The induced map on middle homology, constructed by quotient descent. -/
def homologyMap (f : ChainMap C D) : C.Homology →ₗ[R] D.Homology :=
  C.boundaryInCycles.mapQ D.boundaryInCycles f.cycleMap f.cycleMap_boundaries

/-- The induced map acts on representative cycles as expected. -/
theorem homologyMap_classOf (f : ChainMap C D) (z : C.cycles) :
    f.homologyMap (C.classOf z) = D.classOf (f.cycleMap z) := rfl

/-- Homology preserves identity maps. -/
theorem homologyMap_id : (id C).homologyMap = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨z, rfl⟩ := C.classOf_surjective q
  rfl

/-- Homology preserves the composition of chain maps. -/
theorem homologyMap_comp (g : ChainMap D E) (f : ChainMap C D) :
    (g.comp f).homologyMap = g.homologyMap.comp f.homologyMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨z, rfl⟩ := C.classOf_surjective q
  rfl

/-- The degree-one chain-homotopy equation gives equality on cycle classes. -/
theorem homotopic_class_eq (f g : ChainMap C D)
    (h₀ : C₀ →ₗ[R] D₁) (h₁ : C₁ →ₗ[R] D₂)
    (h : ∀ x, f.f₁ x - g.f₁ x = D.d₂ (h₁ x) + h₀ (C.d₁ x))
    (z : C.cycles) : D.classOf (f.cycleMap z) = D.classOf (g.cycleMap z) := by
  apply (D.classOf_eq_iff _ _).2
  refine ⟨h₁ z, ?_⟩
  change D.d₂ (h₁ z) = f.f₁ z - g.f₁ z
  rw [h z, z.property, map_zero, add_zero]

/-- **Core theorem:** chain-homotopic maps induce equal middle homology maps. -/
theorem homotopic_induce_same_map (f g : ChainMap C D)
    (h₀ : C₀ →ₗ[R] D₁) (h₁ : C₁ →ₗ[R] D₂)
    (h : ∀ x, f.f₁ x - g.f₁ x = D.d₂ (h₁ x) + h₀ (C.d₁ x)) :
    f.homologyMap = g.homologyMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨z, rfl⟩ := C.classOf_surjective q
  exact homotopic_class_eq f g h₀ h₁ h z

end ChainMap
end ThreeTerm
end TopoAtlas
