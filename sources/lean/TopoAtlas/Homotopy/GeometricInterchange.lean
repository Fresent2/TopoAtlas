import TopoAtlas.Homotopy.EckmannHilton

/-! Put the two genuine coordinate concatenations on relative cube-homotopy
classes into the abstract Eckmann–Hilton argument already developed by TopoAtlas. -/
noncomputable section
namespace TopoAtlas.Homotopy.Geometry
open Topology.Homotopy HomotopyGroup GenLoop Homeomorph
variable {N X : Type*} [DecidableEq N] [TopologicalSpace X] {x : X}

/-- Product in one specified direction, with mathlib's path multiplication convention. -/
def along (i : N) (a b : HomotopyGroup N X x) : HomotopyGroup N X x :=
  (auxGroup i).mul a b

/-- On cube representatives the second factor is traversed first. -/
theorem along_mk (i : N) (a b : GenLoop N X x) :
    along i ⟦a⟧ ⟦b⟧ = ⟦transAt i b a⟧ := by
  rw [← fromLoop_trans_toLoop]
  rfl

/-- The two genuine cube operations interchange on the quotient because they
already interchange on representatives, before imposing any commutative group law. -/
theorem interchange (i j : N) (h : j ≠ i) (a b c d : HomotopyGroup N X x) :
    along j (along i a b) (along i c d) = along i (along j a c) (along j b d) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  obtain ⟨d⟩ := d
  change Quotient.mk' _ = _
  apply congrArg Quotient.mk'
  simp only [fromLoop_trans_toLoop, transAt_distrib h, coe_toEquiv, loopHomeo_apply,
    coe_symm_toEquiv, loopHomeo_symm_apply]

/-- A topological realization of both inputs and all laws of DoubleComposition. -/
def cubeCompositions (i j : N) (h : j ≠ i) : DoubleComposition (HomotopyGroup N X x) where
  horizontal := along i
  vertical := along j
  unit := ⟦const⟧
  h_left := (isUnital_auxGroup i).left_id
  h_right := (isUnital_auxGroup i).right_id
  v_left := (isUnital_auxGroup j).left_id
  v_right := (isUnital_auxGroup j).right_id
  interchange := interchange i j h

/-- The elementary argument now applies to actual classes of maps of cubes relative to their boundary. -/
theorem along_comm (i j : N) (h : j ≠ i) (a b : HomotopyGroup N X x) :
    along i a b = along i b a :=
  (cubeCompositions i j h).horizontal_commutative a b

/-- The installed multiplication on higher homotopy groups equals the one selected
by mathlib's group definition, so the geometric interchange proof applies to it. -/
theorem homotopy_mul_comm [Nontrivial N] (a b : HomotopyGroup N X x) : a * b = b * a := by
  let i := Classical.arbitrary N
  obtain ⟨j,hj⟩ := exists_ne i
  exact along_comm i j hj a b

end TopoAtlas.Homotopy.Geometry
