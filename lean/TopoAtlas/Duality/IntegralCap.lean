import TopoAtlas.Duality.IntegralWitnesses
import TopoAtlas.Duality.CapEndpoints

/-! Integral cap product on the same oriented 3-by-3 triangulation.
The domain is ordinary cohomology in reversed degrees; its first
outgoing differential is negated to give cap with a cycle a chain map. -/
namespace TopoAtlas.IntegralCap
open Witnesses TopoAtlas.PeriodicSurface TopoAtlas.Cohomology.TorusExample
open scoped Matrix
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- Incidence numbers include the signs of both endpoints and all three faces. -/
theorem boundaries_from_faces :
    (∀ v e, bd1 v e = (if v = (edgeAt e).2 then 1 else 0) -
      (if v = (edgeAt e).1 then 1 else 0)) ∧
    (∀ e t, bd2 e t = incidenceInt e t) := by decide

/-- Cap evaluates the front face and retains the back face with its actual
oriented coefficient in the previously checked integral fundamental cycle. -/
theorem cap_from_faces :
    (∀ t v, cap2 t v = if (facets t).1 = v then orientation t else 0) ∧
    (∀ e a, cap1 e a = ∑ t : Fin 18, if
      edgeAt a = ((facets t).1,(facets t).2.1) ∧ edgeAt e = (facets t).2
      then orientation t else 0) ∧
    (∀ v t, cap0 v t = if (facets t).2.2 = v then orientation t else 0) := by decide

theorem boundary_square : bd1 * bd2 = 0 := by decide

/-- In cohomological degrees zero and one the signs of d cap are respectively minus and plus. -/
theorem cap_chain : cap1 * (-bd1.transpose) = bd2 * cap2 ∧
    cap0 * bd2.transpose = bd1 * cap1 := by decide

theorem inverse_chain : inverse1 * bd2 = (-bd1.transpose) * inverse2 ∧
    inverse0 * bd1 = bd2.transpose * inverse1 := by decide

theorem source_homotopy :
    inverse2 * cap2 - 1 = sourceH1 * (-bd1.transpose) ∧
    inverse1 * cap1 - 1 = (-bd1.transpose) * sourceH1 + sourceH0 * bd2.transpose ∧
    inverse0 * cap0 - 1 = bd2.transpose * sourceH0 := by decide

theorem target_homotopy :
    cap2 * inverse2 - 1 = targetH1 * bd2 ∧
    cap1 * inverse1 - 1 = bd2 * targetH1 + targetH0 * bd1 ∧
    cap0 * inverse0 - 1 = bd1 * targetH0 := by decide

/-- The coefficient assigned to an increasing edge is the signed number of coordinate seams crossed. -/
def wind (vertical : Bool) (i j : Fin 9) : ℤ :=
  let coord (v : Fin 9) : ℤ := if vertical then (v.val / 3 : ℕ) else (v.val % 3 : ℕ)
  let diff := coord j - coord i
  if diff = 2 then -1 else if diff = -2 then 1 else 0

theorem wind_closed : ∀ axis t, let (i,j,k) := facets t
    wind axis j k - wind axis i k + wind axis i j = 0 := by decide

/-- Integral evaluation of the Alexander–Whitney product on the oriented face sum. -/
def cupTrace (a b : Fin 9 → Fin 9 → ℤ) : ℤ :=
  ∑ t : Fin 18, orientation t * a (facets t).1 (facets t).2.1 * b (facets t).2.1 (facets t).2.2

theorem winding_pairing :
    cupTrace (wind false) (wind false) = 0 ∧ cupTrace (wind false) (wind true) = 1 ∧
    cupTrace (wind true) (wind false) = -1 ∧ cupTrace (wind true) (wind true) = 0 := by decide

noncomputable section

def chains : ThreeTerm ℤ (Fin 18 → ℤ) (Fin 27 → ℤ) (Fin 9 → ℤ) where
  d₂ := Matrix.toLin' bd2
  d₁ := Matrix.toLin' bd1
  square_zero := by rw [← Matrix.toLin'_mul, boundary_square, map_zero]

/-- Negating δ⁰ leaves its kernel and image unchanged, preserving ordinary cohomology. -/
def reversed : ThreeTerm ℤ (Fin 9 → ℤ) (Fin 27 → ℤ) (Fin 18 → ℤ) where
  d₂ := Matrix.toLin' (-bd1.transpose)
  d₁ := Matrix.toLin' bd2.transpose
  square_zero := by
    rw [← Matrix.toLin'_mul, Matrix.mul_neg, ← Matrix.transpose_mul, boundary_square]
    simp

def capMap : ThreeTerm.ChainMap reversed chains where
  f₂ := Matrix.toLin' cap2
  f₁ := Matrix.toLin' cap1
  f₀ := Matrix.toLin' cap0
  comm₂ := by
    change (Matrix.toLin' cap1).comp (Matrix.toLin' (-bd1.transpose)) = _
    rw [← Matrix.toLin'_mul,cap_chain.1,Matrix.toLin'_mul]; rfl
  comm₁ := by
    change (Matrix.toLin' cap0).comp (Matrix.toLin' bd2.transpose) = _
    rw [← Matrix.toLin'_mul,cap_chain.2,Matrix.toLin'_mul]; rfl

def inverseMap : ThreeTerm.ChainMap chains reversed where
  f₂ := Matrix.toLin' inverse2
  f₁ := Matrix.toLin' inverse1
  f₀ := Matrix.toLin' inverse0
  comm₂ := by
    change (Matrix.toLin' inverse1).comp (Matrix.toLin' bd2) = _
    rw [← Matrix.toLin'_mul,inverse_chain.1,Matrix.toLin'_mul]; rfl
  comm₁ := by
    change (Matrix.toLin' inverse0).comp (Matrix.toLin' bd1) = _
    rw [← Matrix.toLin'_mul,inverse_chain.2,Matrix.toLin'_mul]; rfl

/-- H¹ to H₁ on the integral cycles modulo the full integral boundary submodule. -/
def capMiddleDuality : reversed.Homology ≃ₗ[ℤ] chains.Homology :=
  LinearEquiv.ofLinear capMap.homologyMap inverseMap.homologyMap
    (by
      rw [← ThreeTerm.ChainMap.homologyMap_comp, ← ThreeTerm.ChainMap.homologyMap_id (C := chains)]
      apply ThreeTerm.ChainMap.homotopic_induce_same_map _ _ (Matrix.toLin' targetH0) (Matrix.toLin' targetH1)
      intro x
      have h := congrArg (fun M => Matrix.toLin' M x) target_homotopy.2.1
      simpa only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Matrix.toLin'_one,
        LinearMap.id_apply, Matrix.toLin'_mul_apply] using h)
    (by
      rw [← ThreeTerm.ChainMap.homologyMap_comp, ← ThreeTerm.ChainMap.homologyMap_id (C := reversed)]
      apply ThreeTerm.ChainMap.homotopic_induce_same_map _ _ (Matrix.toLin' sourceH0) (Matrix.toLin' sourceH1)
      intro x
      have h := congrArg (fun M => Matrix.toLin' M x) source_homotopy.2.1
      simpa only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Matrix.toLin'_one,
        LinearMap.id_apply, Matrix.toLin'_mul_apply] using h)

/-- H⁰ to H₂, via front-vertex evaluation times each oriented face. -/
def capZeroDuality : LinearMap.ker reversed.d₂ ≃ₗ[ℤ] LinearMap.ker chains.d₂ :=
  GridCap.topEquiv capMap inverseMap
    (by
      intro y hy
      apply sub_eq_zero.mp
      change Matrix.toLin' bd2 y = 0 at hy
      have h := congrArg (fun M => Matrix.toLin' M y) target_homotopy.1
      simpa only [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply,
        Matrix.toLin'_mul_apply, hy, map_zero] using h)
    (by
      intro x hx
      apply sub_eq_zero.mp
      change Matrix.toLin' (-bd1.transpose) x = 0 at hx
      have h := congrArg (fun M => Matrix.toLin' M x) source_homotopy.1
      simpa only [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply,
        Matrix.toLin'_mul_apply, hx, map_zero] using h)

/-- H² to H₀, on the actual cokernels. -/
def capTopDuality :
    ((Fin 18 → ℤ) ⧸ LinearMap.range reversed.d₁) ≃ₗ[ℤ] ((Fin 9 → ℤ) ⧸ LinearMap.range chains.d₁) :=
  GridCap.bottomEquiv capMap inverseMap
    (by
      intro y
      refine ⟨Matrix.toLin' targetH0 y,?_⟩
      have h := congrArg (fun M => Matrix.toLin' M y) target_homotopy.2.2
      simpa only [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply,
        Matrix.toLin'_mul_apply] using h.symm)
    (by
      intro x
      refine ⟨Matrix.toLin' sourceH0 x,?_⟩
      have h := congrArg (fun M => Matrix.toLin' M x) source_homotopy.2.2
      simpa only [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply,
        Matrix.toLin'_mul_apply] using h.symm)

end
end TopoAtlas.IntegralCap
