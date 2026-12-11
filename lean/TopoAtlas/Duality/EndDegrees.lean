import TopoAtlas.Duality.BlockHomology
import TopoAtlas.Duality.PeriodicSurface

/-! Endpoint (co)homology of dual blocks and its specialization to the actual grid. -/
noncomputable section
namespace TopoAtlas.FlagDuality.Surface

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq F] (S : Surface V E F)

theorem map_ker_cob0 : (LinearMap.ker S.cob0).map S.verticesEquiv.toLinearMap =
    LinearMap.ker S.restrict2 := by
  ext t
  constructor
  · rintro ⟨a, ha, rfl⟩
    change S.restrict2 (S.verticesEquiv a) = 0
    have h := LinearMap.congr_fun S.blockMap.comm₂ a
    change S.edgesEquiv (S.cob0 a) = S.restrict2 (S.verticesEquiv a) at h
    rw [← h, (show S.cob0 a = 0 from ha), map_zero]
  · intro ht
    obtain ⟨a,rfl⟩ := S.verticesEquiv.surjective t
    refine ⟨a, ?_, rfl⟩
    apply S.edgesEquiv.injective
    change S.edgesEquiv (S.cob0 a) = S.edgesEquiv 0
    rw [map_zero]
    exact (LinearMap.congr_fun S.blockMap.comm₂ a).trans ht

/-- H⁰ has no incoming differential; the dual 2-block group has no 3-boundaries. -/
def zeroDuality : LinearMap.ker S.cob0 ≃ₗ[ZMod 2] LinearMap.ker S.restrict2 :=
  S.verticesEquiv.ofSubmodules _ _ S.map_ker_cob0

theorem map_range_cob1 : (LinearMap.range S.cob1).map (facesEquiv V E F).toLinearMap =
    LinearMap.range S.restrict1 := by
  ext z
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨S.edgesEquiv b,(LinearMap.congr_fun S.blockMap.comm₁ b).symm⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨b,rfl⟩ := S.edgesEquiv.surjective t
    exact ⟨S.cob1 b,⟨b,rfl⟩,LinearMap.congr_fun S.blockMap.comm₁ b⟩

/-- H² modulo coboundaries and H₀ modulo actual dual-edge boundaries. -/
def topDuality : ((F → ZMod 2) ⧸ LinearMap.range S.cob1) ≃ₗ[ZMod 2]
    ((Blocks0 V E F) ⧸ LinearMap.range S.restrict1) :=
  Submodule.Quotient.equiv _ _ (facesEquiv V E F) S.map_range_cob1

end TopoAtlas.FlagDuality.Surface

namespace TopoAtlas.PeriodicSurface
/-- All three degree-reversing comparisons specialize to the same 9/27/18 complex. -/
def gridDualities := (gridSurface.zeroDuality, gridSurface.middleDuality, gridSurface.topDuality)
end TopoAtlas.PeriodicSurface
