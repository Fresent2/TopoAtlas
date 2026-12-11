import TopoAtlas.CharacteristicClasses.OrientationCriterion
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Orientation obstruction on the nerve of a genuine mathlib vector-bundle atlas. -/
noncomputable section
namespace TopoAtlas.MatrixOrientation.BundleAtlas

variable {V I X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
variable (Z : VectorBundleCore ℝ X (I → ℝ) V)

/-- Columns are the images of the standard frame. The (i,j) matrix sends j-coordinates
to i-coordinates, so the pointwise convention is Mᵢⱼ Mⱼₖ = Mᵢₖ. -/
def coordinateMatrix (i j : V) (x : X) : Matrix I I ℝ :=
  LinearMap.toMatrixAlgEquiv' (Z.coordChange j i x).toLinearMap

theorem coordinate_comp (i j k : V) (x : X)
    (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) (hk : x ∈ Z.baseSet k) :
    coordinateMatrix Z i j x * coordinateMatrix Z j k x = coordinateMatrix Z i k x := by
  unfold coordinateMatrix
  rw [← LinearMap.toMatrixAlgEquiv'_comp]
  apply congrArg LinearMap.toMatrixAlgEquiv'
  apply LinearMap.ext
  intro v
  exact Z.coordChange_comp k j i x ⟨⟨hk,hj⟩,hi⟩ v

theorem coordinate_self (i : V) (x : X) (hx : x ∈ Z.baseSet i) :
    coordinateMatrix Z i i x = 1 := by
  unfold coordinateMatrix
  rw [← LinearMap.toMatrixAlgEquiv'_id]
  apply congrArg LinearMap.toMatrixAlgEquiv'
  apply LinearMap.ext
  intro v
  exact Z.coordChange_self i x hx v

def transition (i j : V) (x : (Z.baseSet i ∩ Z.baseSet j : Set X)) :
    Matrix.GeneralLinearGroup I ℝ where
  val := coordinateMatrix Z i j x.val
  inv := coordinateMatrix Z j i x.val
  val_inv := (coordinate_comp Z i j i x.val x.property.1 x.property.2 x.property.1).trans
    (coordinate_self Z i x.val x.property.1)
  inv_val := (coordinate_comp Z j i j x.val x.property.2 x.property.1 x.property.2).trans
    (coordinate_self Z j x.val x.property.2)

theorem continuous_transition (i j : V) : Continuous fun x : (Z.baseSet i ∩ Z.baseSet j : Set X) =>
    (transition Z i j x : Matrix I I ℝ) := by
  have h : Continuous fun x : (Z.baseSet i ∩ Z.baseSet j : Set X) => Z.coordChange j i x.val :=
    (continuousOn_iff_continuous_restrict.mp (by simpa [Set.inter_comm] using Z.continuousOn_coordChange j i))
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  change Continuous (fun x : (Z.baseSet i ∩ Z.baseSet j : Set X) =>
    LinearMap.toMatrixAlgEquiv' (Z.coordChange j i x.val).toLinearMap a b)
  simp only [LinearMap.toMatrixAlgEquiv'_apply]
  exact (continuous_apply a).comp (h.clm_apply continuous_const)

variable [LinearOrder V]

/-- This atlas constructs a topological vector bundle via mathlib's VectorBundleCore.
Connected overlaps allow its determinant signs to be encoded by one bit per nerve edge. -/
def coverData (connected : ∀ i j, IsPreconnected (Z.baseSet i ∩ Z.baseSet j)) :
    CoverData Z.baseSet I where
  isOpen := Z.isOpen_baseSet
  covers x := ⟨Z.indexAt x, Z.mem_baseSet_at x⟩
  connected := connected
  matrix := transition Z
  continuous := continuous_transition Z
  cocycle i j k x hi hj hk := Units.ext (coordinate_comp Z i j k x hi hj hk)

def firstOrientationClass (connected : ∀ i j, IsPreconnected (Z.baseSet i ∩ Z.baseSet j)) :=
  coverClass (coverData Z connected)

/-- A criterion at all points of all ordered overlaps of the original bundle atlas. -/
theorem vanishes_iff_positive_atlas (connected : ∀ i j, IsPreconnected (Z.baseSet i ∩ Z.baseSet j))
    (axis : I) : firstOrientationClass Z connected =
        Quotient.mk _ (TopoAtlas.OrientationGauge.zeroCycle (nerve Z.baseSet)) ↔
    ∃ h : V → Matrix.GeneralLinearGroup I ℝ, ∀ i j, i < j →
      ∀ x : (Z.baseSet i ∩ Z.baseSet j : Set X),
       0 < ((Matrix.GeneralLinearGroup.det (h i * transition Z i j x * (h j)⁻¹) : ℝˣ) : ℝ) :=
  coverClass_positive_iff (coverData Z connected) axis

end TopoAtlas.MatrixOrientation.BundleAtlas
