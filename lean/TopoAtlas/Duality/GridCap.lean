import TopoAtlas.Duality.CapWitnesses
import TopoAtlas.Duality.EndDegrees
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The cap product with the sum of the eighteen actual faces, over F₂. -/
namespace TopoAtlas.GridCap
open Witnesses TopoAtlas.PeriodicSurface TopoAtlas.Cohomology.TorusExample
open scoped Matrix
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- The columns of the two boundary matrices are the actual edges and actual face boundaries. -/
theorem boundaries_from_faces :
    (∀ v e, bd1 v e = if v ∈ ends e then 1 else 0) ∧
    (∀ e t, bd2 e t = if e ∈ sides t then 1 else 0) := by decide

/-- A degree-zero cochain takes the first vertex; a degree-two cochain leaves the last
vertex. In degree one, read the front edge and return the back edge of each real face. -/
theorem cap_from_faces :
    (∀ t v, cap2 t v = if (facets t).1 = v then 1 else 0) ∧
    (∀ e a, cap1 e a = ∑ t : Fin 18, if
      edgeAt a = ((facets t).1,(facets t).2.1) ∧ edgeAt e = (facets t).2 then 1 else 0) ∧
    (∀ v t, cap0 v t = if (facets t).2.2 = v then 1 else 0) := by decide

/-- Each boundary column is the sum of its incidence faces; endpoint contributions cancel. -/
theorem boundary_square : bd1 * bd2 = 0 := by decide

theorem cochain_square : bd2.transpose * bd1.transpose = 0 := by
  rw [← Matrix.transpose_mul, boundary_square, Matrix.transpose_zero]

/-- The boundary identity for cap with the closed fundamental cycle, evaluated on every
basis element. No additivity or cycle condition on the input cochain is required. -/
theorem cap_chain : cap1 * bd1.transpose = bd2 * cap2 ∧
    cap0 * bd2.transpose = bd1 * cap1 := by decide

theorem inverse_chain : inverse1 * bd2 = bd1.transpose * inverse2 ∧
    inverse0 * bd1 = bd2.transpose * inverse1 := by decide

theorem source_homotopy :
    inverse2 * cap2 - 1 = sourceH1 * bd1.transpose ∧
    inverse1 * cap1 - 1 = bd1.transpose * sourceH1 + sourceH0 * bd2.transpose ∧
    inverse0 * cap0 - 1 = bd2.transpose * sourceH0 := by decide

theorem target_homotopy :
    cap2 * inverse2 - 1 = targetH1 * bd2 ∧
    cap1 * inverse1 - 1 = bd2 * targetH1 + targetH0 * bd1 ∧
    cap0 * inverse0 - 1 = bd1 * targetH0 := by decide

end TopoAtlas.GridCap
