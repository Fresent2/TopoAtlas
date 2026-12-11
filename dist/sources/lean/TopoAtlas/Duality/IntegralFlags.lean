import TopoAtlas.Duality.IntegralCap

/-! Oriented barycentric blocks on the periodic surface. A flag simplex is
ordered by dimension; its coefficient records its orientation relative to the
original oriented simplex. Missing incidences have coefficient zero. -/
namespace TopoAtlas.IntegralCap
open Witnesses TopoAtlas.PeriodicSurface TopoAtlas.Cohomology.TorusExample
open scoped Matrix
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- Coefficient of [b_edge,b_face] in the dual block of the increasing edge. -/
def segment (e : Fin 27) (t : Fin 18) : ℤ := orientation t * incidenceInt e t

/-- Coefficient of [v,b_edge,b_face] in the dual block of v. The minus sign
makes the ordered subtriangle at the first vertex and front edge positive. -/
def flag (v : Fin 9) (e : Fin 27) (t : Fin 18) : ℤ := -(bd1 v e) * segment e t

theorem segment_support : ∀ e t, segment e t ≠ 0 ↔ e ∈ sides t := by decide

theorem flag_support : ∀ v e t, flag v e t ≠ 0 ↔ v ∈ ends e ∧ e ∈ sides t := by decide

/-- In ∂[b_e,b_t], the coefficient at [b_e] sums to zero over incident faces;
the surviving [b_t] has coefficient orientation(t) times the incidence of e. -/
theorem segment_cancellation (e : Fin 27) : ∑ t, segment e t = 0 :=
  oriented_cycle.2 e

/-- In ∂[v,b_e,b_t], the [v,b_t] and [v,b_e] contributions vanish after
summing the valid flags. The [b_e,b_t] contribution is -δ(v)(e) times its
oriented dual segment, exactly the sign in the reversed cochain complex. -/
theorem flag_cancellation :
    (∀ v t, ∑ e, flag v e t = 0) ∧ (∀ v e, ∑ t, flag v e t = 0) := by decide

/-- Normalize the flag's last-vertex image, dropping repeated vertices. In
all degrees the projected signed blocks equal cap with the integral fundamental
cycle. Each summand before projection is an actual barycentric flag. -/
theorem signed_last_vertex_is_cap :
    (∀ t v, (∑ e, if v < (edgeAt e).2 ∧ (edgeAt e).2 < (facets t).2.2
      then flag v e t else 0) = cap2 t v) ∧
    (∀ e a, (∑ t, if edgeAt e = ((edgeAt a).2,(facets t).2.2)
      then segment a t else 0) = cap1 e a) ∧
    (∀ v t, (if v = (facets t).2.2 then orientation t else 0) = cap0 v t) := by decide

end TopoAtlas.IntegralCap
