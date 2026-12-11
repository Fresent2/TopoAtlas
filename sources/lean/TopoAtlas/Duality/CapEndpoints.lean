import TopoAtlas.Duality.CapDuality
import TopoAtlas.Duality.LastVertex

/-! Degree zero and degree two of the same cap map, and its last-vertex comparison. -/
noncomputable section
namespace TopoAtlas.GridCap
open Witnesses TopoAtlas.PeriodicSurface TopoAtlas.FlagDuality
open scoped Matrix
set_option maxHeartbeats 300000
set_option maxRecDepth 16000

section FunctorialEndpoints
variable {R : Type*} [Ring R] {A B C D E F : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  [Module R A] [Module R B] [Module R C] [Module R D] [Module R E] [Module R F]
  {U : ThreeTerm R A B C} {T : ThreeTerm R D E F} (f : ThreeTerm.ChainMap U T)

def kernelMap : LinearMap.ker U.d₂ →ₗ[R] LinearMap.ker T.d₂ :=
  (f.f₂.comp (LinearMap.ker U.d₂).subtype).codRestrict _ (by
    rintro ⟨x,hx⟩
    change T.d₂ (f.f₂ x) = 0
    calc
      _ = f.f₁ (U.d₂ x) := (LinearMap.congr_fun f.comm₂ x).symm
      _ = 0 := by rw [show U.d₂ x = 0 from hx, map_zero])

def cokernelMap : (C ⧸ LinearMap.range U.d₁) →ₗ[R] (F ⧸ LinearMap.range T.d₁) :=
  (LinearMap.range U.d₁).mapQ (LinearMap.range T.d₁) f.f₀ (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f.f₁ x,(LinearMap.congr_fun f.comm₁ x).symm⟩)
variable (g : ThreeTerm.ChainMap T U)

/-- Inverse identities on cycles give inverse restrictions in top chain degree. -/
def topEquiv
    (right : ∀ y, T.d₂ y = 0 → f.f₂ (g.f₂ y) = y)
    (left : ∀ x, U.d₂ x = 0 → g.f₂ (f.f₂ x) = x) :
    LinearMap.ker U.d₂ ≃ₗ[R] LinearMap.ker T.d₂ :=
  LinearEquiv.ofLinear (kernelMap f) (kernelMap g)
    (LinearMap.ext (fun y => Subtype.ext (right y.val y.property)))
    (LinearMap.ext (fun x => Subtype.ext (left x.val x.property)))

/-- The differences from identity must be actual boundaries in the endpoint quotient. -/
def bottomEquiv
    (right : ∀ y, f.f₀ (g.f₀ y) - y ∈ LinearMap.range T.d₁)
    (left : ∀ x, g.f₀ (f.f₀ x) - x ∈ LinearMap.range U.d₁) :
    (C ⧸ LinearMap.range U.d₁) ≃ₗ[R] (F ⧸ LinearMap.range T.d₁) :=
  LinearEquiv.ofLinear (cokernelMap f) (cokernelMap g)
    (by apply LinearMap.ext; intro y; induction y using Submodule.Quotient.induction_on with
        | _ v => exact (Submodule.Quotient.eq _).mpr (right v))
    (by apply LinearMap.ext; intro x; induction x using Submodule.Quotient.induction_on with
        | _ v => exact (Submodule.Quotient.eq _).mpr (left v))

end FunctorialEndpoints

theorem source_top (x : Fin 9 → ZMod 2) (hx : gridSurface.cob0 x = 0) :
    inverseMap.f₂ (capMap.f₂ x) = x := by
  rw [cob0_matrix] at hx
  apply sub_eq_zero.mp
  have h := congrArg (fun M => Matrix.toLin' M x) source_homotopy.1
  simpa only [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply,
    Matrix.toLin'_mul_apply, hx, map_zero] using h

theorem target_top (x : Fin 18 → ZMod 2) (hx : Matrix.toLin' bd2 x = 0) :
    capMap.f₂ (inverseMap.f₂ x) = x := by
  apply sub_eq_zero.mp
  have h := congrArg (fun M => Matrix.toLin' M x) target_homotopy.1
  simpa only [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply,
    Matrix.toLin'_mul_apply, hx, map_zero] using h

/-- H⁰ to primal H₂. The forward map evaluates a zero-cocycle at each first vertex. -/
def capZeroDuality := topEquiv capMap inverseMap target_top source_top

theorem source_bottom (x : Fin 18 → ZMod 2) :
    inverseMap.f₀ (capMap.f₀ x) - x ∈ LinearMap.range gridSurface.cob1 := by
  refine ⟨Matrix.toLin' sourceH0 x,?_⟩
  rw [cob1_matrix]
  have h := congrArg (fun M => Matrix.toLin' M x) source_homotopy.2.2
  simpa only [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply,
    Matrix.toLin'_mul_apply] using h.symm

theorem target_bottom (x : Fin 9 → ZMod 2) :
    capMap.f₀ (inverseMap.f₀ x) - x ∈ LinearMap.range primal.d₁ := by
  refine ⟨Matrix.toLin' targetH0 x,?_⟩
  have h := congrArg (fun M => Matrix.toLin' M x) target_homotopy.2.2
  simpa only [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply,
    Matrix.toLin'_mul_apply] using h.symm

/-- H² to primal H₀, both quotients by the full incidence image. -/
def capTopDuality := bottomEquiv capMap inverseMap target_bottom source_bottom

/-- Last-vertex pushforward, written in the basis of actual dual blocks. -/
def lastVertexMap : ThreeTerm.ChainMap gridSurface.blockComplex primal where
  f₂ := (Matrix.toLin' lastBlock2).comp gridSurface.verticesEquiv.symm.toLinearMap
  f₁ := (Matrix.toLin' lastBlock1).comp gridSurface.edgesEquiv.symm.toLinearMap
  f₀ := (Matrix.toLin' lastBlock0).comp (Surface.facesEquiv (Fin 9) (Fin 27) (Fin 18)).symm.toLinearMap
  comm₂ := by
    rw [last_vertex_dual_is_cap.1,last_vertex_dual_is_cap.2.1]
    exact (capMap.comp gridSurface.inverseBlockMap).comm₂
  comm₁ := by
    rw [last_vertex_dual_is_cap.2.2,last_vertex_dual_is_cap.2.1]
    exact (capMap.comp gridSurface.inverseBlockMap).comm₁

theorem lastVertex_eq_comp : lastVertexMap = capMap.comp gridSurface.inverseBlockMap := by
  unfold lastVertexMap
  simp only [last_vertex_dual_is_cap.1,last_vertex_dual_is_cap.2.1,last_vertex_dual_is_cap.2.2]
  rfl

/-- The geometric last-vertex map identifies dual-block homology with primal homology. -/
def blockToPrimal : gridSurface.blockComplex.Homology ≃ₗ[ZMod 2] primal.Homology :=
  gridSurface.middleDuality.symm.trans capMiddleDuality

theorem lastVertex_on_homology : lastVertexMap.homologyMap = blockToPrimal.toLinearMap := by
  rw [lastVertex_eq_comp, ThreeTerm.ChainMap.homologyMap_comp]
  rfl

theorem block_then_last_is_cap : lastVertexMap.homologyMap.comp gridSurface.blockMap.homologyMap =
    capMap.homologyMap := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,lastVertex_on_homology]
  change capMiddleDuality (gridSurface.middleDuality.symm (gridSurface.middleDuality x)) = capMiddleDuality x
  rw [LinearEquiv.symm_apply_apply]

end TopoAtlas.GridCap
