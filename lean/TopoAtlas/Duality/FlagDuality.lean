import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

/-! Dual blocks over F₂ inside barycentric chains. A p-simplex is represented
by the strict incidence flag of its barycentres. Boundary drops one flag entry. -/
namespace TopoAtlas.FlagDuality
open Finset
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- Incidence hypotheses used by the chain identity, not a topological-manifold axiom.
A separate vertex-link test is needed to identify dual vertex blocks with disks. -/
structure Surface (V E F : Type*) [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F] where
  ends : E → Finset V
  sides : F → Finset E
  ends_pair : ∀ e, (ends e).card = 2
  sides_three : ∀ f, (sides f).card = 3
  edge_faces : ∀ e, (univ.filter fun f => e ∈ sides f).card = 2
  corner : ∀ v f, ((sides f).filter fun e => v ∈ ends e).card = 0 ∨
    ((sides f).filter fun e => v ∈ ends e).card = 2
  vertex_flag : ∀ v, ∃ e f, v ∈ ends e ∧ e ∈ sides f

/-- Coefficients of the three kinds of barycentric edge. -/
@[ext]
structure OneFlags (V E F : Type*) where
  ve : V → E → ZMod 2
  vf : V → F → ZMod 2
  ef : E → F → ZMod 2

/-- Coefficients at the three kinds of barycentre. -/
@[ext]
structure Centers (V E F : Type*) where
  vertex : V → ZMod 2
  edge : E → ZMod 2
  face : F → ZMod 2

/-- All three boundary edges of a flag triangle [v,e,f] occur once. Arrays are extended by zero outside support. -/
def boundaryTwo (t : V → E → F → ZMod 2) : OneFlags V E F :=
  ⟨fun v e => ∑ f, t v e f, fun v f => ∑ e, t v e f, fun e f => ∑ v, t v e f⟩

/-- Each flag edge contributes at both of its endpoints. -/
def boundaryOne (c : OneFlags V E F) : Centers V E F :=
  ⟨fun v => (∑ e, c.ve v e) + ∑ f, c.vf v f,
   fun e => (∑ v, c.ve v e) + ∑ f, c.ef e f,
   fun f => (∑ v, c.vf v f) + ∑ e, c.ef e f⟩

theorem twice_zero (a : ZMod 2) : a + a = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) a

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem boundary_squared (t : V → E → F → ZMod 2) :
    boundaryOne (boundaryTwo t) = ⟨0,0,0⟩ := by
  ext a <;> simp only [boundaryOne, boundaryTwo, Pi.zero_apply] <;>
    conv_lhs => lhs; rw [Finset.sum_comm]
  all_goals exact twice_zero _

namespace Surface
variable (S : Surface V E F)

/-- Each triangle contributes all flags starting at its chosen vertex, and no unsupported flag. -/
def dualTwo (a : V → ZMod 2) (v : V) (e : E) (f : F) : ZMod 2 :=
  if v ∈ S.ends e ∧ e ∈ S.sides f then a v else 0

/-- Each original edge contributes the half-edges from its barycentre to its two incident face centres. -/
def dualOne (b : E → ZMod 2) : OneFlags V E F :=
  ⟨0, 0, fun e f => if e ∈ S.sides f then b e else 0⟩

/-- The dual of a triangle is its own barycentre. -/
def dualZero (c : F → ZMod 2) : Centers V E F := ⟨0,0,c⟩

def deltaVertex (a : V → ZMod 2) (e : E) : ZMod 2 := ∑ v ∈ S.ends e, a v

def deltaEdge (b : E → ZMod 2) (f : F) : ZMod 2 := ∑ e ∈ S.sides f, b e

theorem even_smul {m : ℕ} (hm : m = 0 ∨ m = 2) (a : ZMod 2) : m • a = 0 := by
  rcases hm with rfl | rfl
  · exact zero_nsmul a
  · exact (two_nsmul a).trans (twice_zero a)

/-- Boundary of the 2-block: the v-e terms cancel by the two faces on each edge,
the v-f terms cancel by the two edges of a corner; the e-f terms give δa. -/
theorem boundary_dualTwo (a : V → ZMod 2) :
    boundaryTwo (S.dualTwo a) = S.dualOne (S.deltaVertex a) := by
  apply OneFlags.ext
  · funext v e
    change (∑ f, if v ∈ S.ends e ∧ e ∈ S.sides f then a v else 0) = 0
    by_cases h : v ∈ S.ends e
    · simp only [h, true_and, ← Finset.sum_filter, Finset.sum_const]
      exact even_smul (Or.inr (S.edge_faces e)) _
    · simp [h]
  · funext v f
    change (∑ e, if v ∈ S.ends e ∧ e ∈ S.sides f then a v else 0) = 0
    have hf : (univ.filter fun e => v ∈ S.ends e ∧ e ∈ S.sides f) =
        (S.sides f).filter fun e => v ∈ S.ends e := by ext e; simp [and_comm]
    rw [← Finset.sum_filter, Finset.sum_const, hf]
    exact even_smul (S.corner v f) _
  · funext e f
    change (∑ v, if v ∈ S.ends e ∧ e ∈ S.sides f then a v else 0) = _
    by_cases h : e ∈ S.sides f
    · simp [dualOne, h, deltaVertex]
    · simp [dualOne, h]

/-- Boundary of a dual edge: its own barycentre occurs twice; its two endpoints
are the incident face barycentres. -/
theorem boundary_dualOne (b : E → ZMod 2) :
    boundaryOne (S.dualOne b) = dualZero (S.deltaEdge b) := by
  apply Centers.ext
  · funext v
    simp [boundaryOne, dualOne, dualZero]
  · funext e
    simp only [boundaryOne, dualOne, dualZero, Pi.zero_apply, Finset.sum_const_zero, zero_add,
      ← Finset.sum_filter, Finset.sum_const]
    exact even_smul (Or.inr (S.edge_faces e)) _
  · funext f
    simp [boundaryOne, dualOne, dualZero, deltaEdge, ← Finset.sum_filter]

/-- Recover each vertex coefficient by evaluating one genuine flag. -/
theorem dualTwo_injective : Function.Injective S.dualTwo := by
  intro a b h
  funext v
  obtain ⟨e,f,hv,he⟩ := S.vertex_flag v
  have := congrFun (congrFun (congrFun h v) e) f
  simpa [dualTwo,hv,he] using this

/-- Recover each edge coefficient at one of its two actual incidents. -/
theorem dualOne_injective : Function.Injective S.dualOne := by
  intro a b h
  funext e
  have hn : (univ.filter fun f => e ∈ S.sides f).Nonempty := Finset.card_pos.mp (by rw [S.edge_faces]; decide)
  obtain ⟨f,hf⟩ := hn
  have he := (Finset.mem_filter.mp hf).2
  have := congrArg (fun z : OneFlags V E F => z.ef e f) h
  simpa [dualOne,he] using this

omit [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem dualZero_injective : Function.Injective (dualZero (V := V) (E := E) (F := F)) :=
  fun _ _ h => congrArg Centers.face h

end Surface
end TopoAtlas.FlagDuality
