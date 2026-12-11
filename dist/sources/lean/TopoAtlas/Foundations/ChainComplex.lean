import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Three-term chain complexes and their middle homology

This small module presents the usual cycles / boundaries construction in the
language of modules. It is an algebraic model, not a replacement definition
of the singular chains of a topological space.
-/

namespace TopoAtlas

universe u v w x

/-- A three-term chain complex `C₂ → C₁ → C₀` over a ring. -/
structure ThreeTerm (R : Type u) [Ring R]
    (C₂ : Type v) (C₁ : Type w) (C₀ : Type x)
    [AddCommGroup C₂] [Module R C₂]
    [AddCommGroup C₁] [Module R C₁]
    [AddCommGroup C₀] [Module R C₀] where
  d₂ : C₂ →ₗ[R] C₁
  d₁ : C₁ →ₗ[R] C₀
  square_zero : d₁.comp d₂ = 0

namespace ThreeTerm

variable {R : Type u} [Ring R]
variable {C₂ : Type v} {C₁ : Type w} {C₀ : Type x}
variable [AddCommGroup C₂] [Module R C₂]
variable [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₀] [Module R C₀]
variable (C : ThreeTerm R C₂ C₁ C₀)

/-- The cycle submodule in the middle degree. -/
def cycles : Submodule R C₁ := LinearMap.ker C.d₁

/-- The boundary submodule, before restricting it to cycles. -/
def boundaries : Submodule R C₁ := LinearMap.range C.d₂

/-- The boundary of a boundary is zero, evaluated on a chain. -/
theorem d₁_d₂ (x : C₂) : C.d₁ (C.d₂ x) = 0 :=
  LinearMap.congr_fun C.square_zero x

/-- Every boundary is a cycle. -/
theorem boundaries_le_cycles : C.boundaries ≤ C.cycles := by
  rintro z ⟨x, rfl⟩
  exact C.d₁_d₂ x

/-- Cycle membership is precisely the equation `d₁ z = 0`. -/
theorem mem_cycles_iff (z : C₁) : z ∈ C.cycles ↔ C.d₁ z = 0 := Iff.rfl

/-- Boundary membership asks for an actual bounding chain. -/
theorem mem_boundaries_iff (z : C₁) :
    z ∈ C.boundaries ↔ ∃ x : C₂, C.d₂ x = z := Iff.rfl

/-- Regard the boundary submodule as a submodule of the cycle module. -/
def boundaryInCycles : Submodule R C.cycles :=
  C.boundaries.comap C.cycles.subtype

/-- The middle homology module. -/
abbrev Homology := C.cycles ⧸ C.boundaryInCycles

/-- Send a cycle to its homology class. -/
def classOf : C.cycles →ₗ[R] C.Homology := C.boundaryInCycles.mkQ

/-- A cycle represents zero exactly when it bounds. -/
theorem classOf_eq_zero_iff (z : C.cycles) :
    C.classOf z = 0 ↔ (z : C₁) ∈ C.boundaries := by
  change C.boundaryInCycles.mkQ z = 0 ↔ z ∈ C.boundaryInCycles
  exact Submodule.Quotient.mk_eq_zero C.boundaryInCycles

/-- Homology classes are equal exactly when the cycles differ by a boundary. -/
theorem classOf_eq_iff (z w : C.cycles) :
    C.classOf z = C.classOf w ↔ ((z : C₁) - (w : C₁)) ∈ C.boundaries := by
  rw [← sub_eq_zero, ← map_sub, C.classOf_eq_zero_iff]
  rfl

/-- A cycle obtained by taking a boundary. -/
def boundaryCycle (x : C₂) : C.cycles := ⟨C.d₂ x, C.d₁_d₂ x⟩

/-- Boundary cycles represent zero in homology. -/
theorem classOf_boundaryCycle (x : C₂) : C.classOf (C.boundaryCycle x) = 0 := by
  apply (C.classOf_eq_zero_iff _).2
  exact ⟨x, rfl⟩

/-- All classes have a cycle representative. -/
theorem classOf_surjective : Function.Surjective C.classOf :=
  Submodule.mkQ_surjective C.boundaryInCycles

/-- A cycle differs from itself by the boundary of zero. -/
theorem cycle_difference_self (z : C.cycles) :
    ((z : C₁) - z) ∈ C.boundaries := by
  simp only [sub_self]
  exact C.boundaries.zero_mem

/-- Exactness at the middle term is equivalent to every cycle bounding. -/
theorem exact_iff_cycles_bound : C.boundaries = C.cycles ↔
    ∀ z : C.cycles, (z : C₁) ∈ C.boundaries := by
  constructor
  · intro h z
    rw [h]
    exact z.property
  · intro h
    exact le_antisymm C.boundaries_le_cycles (fun z hz => h ⟨z, hz⟩)

/-- Exactness forces every homology class to vanish. -/
theorem homology_eq_zero_of_exact (h : C.boundaries = C.cycles)
    (q : C.Homology) : q = 0 := by
  obtain ⟨z, rfl⟩ := C.classOf_surjective q
  apply (C.classOf_eq_zero_iff z).2
  rw [h]
  exact z.property

/-- If every homology class vanishes then the complex is exact in the middle. -/
theorem exact_of_homology_eq_zero (h : ∀ q : C.Homology, q = 0) :
    C.boundaries = C.cycles := by
  apply (C.exact_iff_cycles_bound).2
  intro z
  exact (C.classOf_eq_zero_iff z).1 (h (C.classOf z))

/-- A proof-friendly characterization of exactness. -/
theorem exact_iff_homology_eq_zero : C.boundaries = C.cycles ↔
    ∀ q : C.Homology, q = 0 :=
  ⟨C.homology_eq_zero_of_exact, C.exact_of_homology_eq_zero⟩

end ThreeTerm
end TopoAtlas
