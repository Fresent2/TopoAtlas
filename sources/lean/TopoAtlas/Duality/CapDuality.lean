import TopoAtlas.Duality.GridCap

/-! Cap with the geometric mod-two fundamental chain induces genuine quotient equivalences. -/
noncomputable section
namespace TopoAtlas.GridCap
open Witnesses TopoAtlas.PeriodicSurface TopoAtlas.FlagDuality
open scoped Matrix

theorem cob0_matrix : gridSurface.cob0 = Matrix.toLin' bd1.transpose := by
  apply LinearMap.ext
  intro a
  funext e
  change (∑ v ∈ ends e, a v) = ∑ v, bd1 v e * a v
  simp only [boundaries_from_faces.1, ite_mul, one_mul, zero_mul]
  simp

theorem cob1_matrix : gridSurface.cob1 = Matrix.toLin' bd2.transpose := by
  apply LinearMap.ext
  intro b
  funext t
  change (∑ e ∈ sides t, b e) = ∑ e, bd2 e t * b e
  simp only [boundaries_from_faces.2, ite_mul, one_mul, zero_mul]
  simp

/-- Ordinary chains supported on the actual vertices, edges and triangles. -/
def primal : ThreeTerm (ZMod 2) (Fin 18 → ZMod 2) (Fin 27 → ZMod 2) (Fin 9 → ZMod 2) where
  d₂ := Matrix.toLin' bd2
  d₁ := Matrix.toLin' bd1
  square_zero := by rw [← Matrix.toLin'_mul, boundary_square, map_zero]

/-- The source is the very cochain complex used to define the dual-block comparison. -/
def capMap : ThreeTerm.ChainMap gridSurface.cochainComplex primal where
  f₂ := Matrix.toLin' cap2
  f₁ := Matrix.toLin' cap1
  f₀ := Matrix.toLin' cap0
  comm₂ := by
    change (Matrix.toLin' cap1).comp gridSurface.cob0 = (Matrix.toLin' bd2).comp (Matrix.toLin' cap2)
    rw [cob0_matrix, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, cap_chain.1]
  comm₁ := by
    change (Matrix.toLin' cap0).comp gridSurface.cob1 = (Matrix.toLin' bd1).comp (Matrix.toLin' cap1)
    rw [cob1_matrix, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, cap_chain.2]

def inverseMap : ThreeTerm.ChainMap primal gridSurface.cochainComplex where
  f₂ := Matrix.toLin' inverse2
  f₁ := Matrix.toLin' inverse1
  f₀ := Matrix.toLin' inverse0
  comm₂ := by
    change (Matrix.toLin' inverse1).comp (Matrix.toLin' bd2) = gridSurface.cob0.comp (Matrix.toLin' inverse2)
    rw [cob0_matrix, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, inverse_chain.1]
  comm₁ := by
    change (Matrix.toLin' inverse0).comp (Matrix.toLin' bd1) = gridSurface.cob1.comp (Matrix.toLin' inverse1)
    rw [cob1_matrix, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, inverse_chain.2]

/-- Convert a coefficient identity to a chain homotopy on every input vector. -/
theorem source_middle (x : Fin 27 → ZMod 2) :
    inverseMap.f₁ (capMap.f₁ x) - x =
      gridSurface.cob0 (Matrix.toLin' sourceH1 x) + Matrix.toLin' sourceH0 (gridSurface.cob1 x) := by
  rw [cob0_matrix,cob1_matrix]
  have eqn := congrArg (fun M => Matrix.toLin' M x) source_homotopy.2.1
  simpa only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Matrix.toLin'_one,
    LinearMap.id_apply, Matrix.toLin'_mul_apply] using eqn

theorem target_middle (x : Fin 27 → ZMod 2) :
    capMap.f₁ (inverseMap.f₁ x) - x =
      primal.d₂ (Matrix.toLin' targetH1 x) + Matrix.toLin' targetH0 (primal.d₁ x) := by
  have eqn := congrArg (fun M => Matrix.toLin' M x) target_homotopy.2.1
  simpa only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Matrix.toLin'_one,
    LinearMap.id_apply, Matrix.toLin'_mul_apply] using eqn

/-- The forward map on actual cycles modulo boundaries is induced by cap, with an
independently kernel-checked inverse and two chain-homotopy witnesses. -/
def capMiddleDuality : gridSurface.cochainComplex.Homology ≃ₗ[ZMod 2] primal.Homology :=
  LinearEquiv.ofLinear capMap.homologyMap inverseMap.homologyMap
    (by
      rw [← ThreeTerm.ChainMap.homologyMap_comp, ← ThreeTerm.ChainMap.homologyMap_id (C := primal)]
      apply ThreeTerm.ChainMap.homotopic_induce_same_map _ _ (Matrix.toLin' targetH0) (Matrix.toLin' targetH1)
      exact target_middle)
    (by
      rw [← ThreeTerm.ChainMap.homologyMap_comp, ← ThreeTerm.ChainMap.homologyMap_id (C := gridSurface.cochainComplex)]
      apply ThreeTerm.ChainMap.homotopic_induce_same_map _ _ (Matrix.toLin' sourceH0) (Matrix.toLin' sourceH1)
      exact source_middle)

end TopoAtlas.GridCap
