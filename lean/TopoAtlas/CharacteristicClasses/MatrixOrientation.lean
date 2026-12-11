import TopoAtlas.CharacteristicClasses.OrientationGauge
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Matrix

/-! Orientation parity is extracted from actual invertible real matrices. Triangle identities
are imposed only on actual faces. Gauge changes act on matrices before passage to the quotient. -/
namespace TopoAtlas.MatrixOrientation

open TopoAtlas.Cohomology.LowDegree
open TopoAtlas.OrientationGauge

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder V]

/-- The sign bit of a nonzero determinant: zero for positive, one for negative. -/
noncomputable def parity (A : Matrix.GeneralLinearGroup ι ℝ) : ZMod 2 :=
  if 0 < ((Matrix.GeneralLinearGroup.det A : ℝˣ) : ℝ) then 0 else 1

/-- The determinant sign converts matrix composition to addition of bits. -/
theorem parity_mul (A B : Matrix.GeneralLinearGroup ι ℝ) :
    parity (A * B) = parity A + parity B := by
  let a : ℝˣ := Matrix.GeneralLinearGroup.det A
  let b : ℝˣ := Matrix.GeneralLinearGroup.det B
  have ha := a.ne_zero
  have hb := b.ne_zero
  unfold parity
  rw [map_mul, Units.val_mul]
  change (if 0 < (a : ℝ) * (b : ℝ) then 0 else 1) =
    (if 0 < (a : ℝ) then 0 else 1) + (if 0 < (b : ℝ) then 0 else 1)
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with k | k
  · simp only [mul_pos_of_neg_of_neg h k, if_true, not_lt.mpr h.le, not_lt.mpr k.le, if_false]
    decide
  · simp [h.not_gt, k, (mul_neg_of_neg_of_pos h k).not_gt]
  · simp [h, k.not_gt, (mul_neg_of_pos_of_neg h k).not_gt]
  · simp [h, k, mul_pos h k]

/-- The identity matrix preserves orientation. -/
theorem parity_one : parity (1 : Matrix.GeneralLinearGroup ι ℝ) = 0 := by
  simp [parity]

/-- Inverse coordinate changes contribute the opposite bit. -/
theorem parity_inv (A : Matrix.GeneralLinearGroup ι ℝ) : parity A⁻¹ = -parity A := by
  apply eq_neg_of_add_eq_zero_left
  rw [← parity_mul, inv_mul_cancel, parity_one]

/-- GL-valued transition matrices on the edges of the given ordered nerve. Values
outside the edges are arbitrary extensions and have no effect on the quotient. -/
structure Transitions (K : ThreeSkeleton V) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  matrix : V → V → Matrix.GeneralLinearGroup ι ℝ
  triangle_mul : ∀ i j k, K.triangle i j k → matrix i j * matrix j k = matrix i k

variable {K : ThreeSkeleton V}

/-- The matrix cocycle law implies the additive cocycle equation on every admitted triangle. -/
noncomputable def orientationCycle (g : Transitions K ι) : Cycle1 (R := ZMod 2) K :=
  ⟨fun i j => parity (g.matrix i j), by
    intro i j k h
    have he := congrArg parity (g.triangle_mul i j k h)
    rw [parity_mul] at he
    change parity (g.matrix j k) - parity (g.matrix i k) + parity (g.matrix i j) = 0
    rw [← he]
    abel⟩

/-- A change of trivializations acts on the actual GL-valued transition data. -/
def changeFrames (g : Transitions K ι) (h : V → Matrix.GeneralLinearGroup ι ℝ) :
    Transitions K ι where
  matrix i j := h i * g.matrix i j * (h j)⁻¹
  triangle_mul i j k face := by
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (g.matrix i j), g.triangle_mul i j k face]

/-- Extracting orientation bits commutes with changing matrix frames. -/
theorem cycle_changeFrames (g : Transitions K ι) (h : V → Matrix.GeneralLinearGroup ι ℝ) :
    orientationCycle (changeFrames g h) = gauge K (orientationCycle g) (fun i => parity (h i)) := by
  apply Subtype.ext
  funext i j
  change parity (h i * g.matrix i j * (h j)⁻¹) = parity (h i) + parity (g.matrix i j) - parity (h j)
  rw [parity_mul, parity_mul, parity_inv, sub_eq_add_neg]

/-- The class in the actual supported H¹ quotient of the nerve. -/
noncomputable def orientationClass (g : Transitions K ι) : H1 (R := ZMod 2) K :=
  Quotient.mk _ (orientationCycle g)

/-- Matrix frame changes preserve the orientation cohomology class. -/
theorem class_changeFrames (g : Transitions K ι) (h : V → Matrix.GeneralLinearGroup ι ℝ) :
    orientationClass (changeFrames g h) = orientationClass g := by
  unfold orientationClass
  rw [cycle_changeFrames]
  exact class_gauge_invariant K _ _

/-- A continuous nowhere-zero real determinant has the same sign everywhere on
a preconnected overlap. The argument uses the intermediate value theorem. -/
theorem sign_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {d : X → ℝ} (hd : Continuous d) (hn : ∀ x, d x ≠ 0) (x y : X) : 0 < d x ↔ 0 < d y := by
  have forward : ∀ u v, 0 < d u → 0 < d v := by
    intro u v hu
    by_contra hv
    obtain ⟨z, hz⟩ := intermediate_value_univ (a := v) (b := u) hd
      (show (0 : ℝ) ∈ Set.Icc (d v) (d u) from ⟨le_of_not_gt hv, hu.le⟩)
    exact hn z hz
  exact ⟨forward x y, forward y x⟩

/-- Constancy of the extracted bit on a preconnected continuous matrix overlap. -/
theorem overlap_parity_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (g : X → Matrix.GeneralLinearGroup ι ℝ)
    (hc : Continuous fun x => (g x : Matrix ι ι ℝ)) (x y : X) :
    parity (g x) = parity (g y) := by
  have hd : Continuous fun x => ((Matrix.GeneralLinearGroup.det (g x) : ℝˣ) : ℝ) := by
    exact continuous_id.matrix_det.comp hc
  have h := sign_constant hd (fun z => (Matrix.GeneralLinearGroup.det (g z)).ne_zero) x y
  unfold parity
  by_cases hx : 0 < ((Matrix.GeneralLinearGroup.det (g x) : ℝˣ) : ℝ)
  · rw [if_pos hx, if_pos (h.mp hx)]
  · rw [if_neg hx, if_neg (fun hy => hx (h.mpr hy))]

/-- A coordinate reflection in any specified axis has determinant −1. -/
noncomputable def reflection (axis : ι) : Matrix.GeneralLinearGroup ι ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal fun i => if axis = i then (-1 : ℝ) else 1)
    (by simp [Matrix.det_diagonal])

theorem parity_reflection (axis : ι) : parity (reflection axis) = 1 := by
  change (if 0 < (Matrix.diagonal fun i => if axis = i then (-1 : ℝ) else 1).det
    then (0 : ZMod 2) else 1) = 1
  simp [Matrix.det_diagonal]

/-- Lift either sign choice to an actual change of coordinates. -/
noncomputable def frameFor (axis : ι) (b : ZMod 2) : Matrix.GeneralLinearGroup ι ℝ :=
  if b = 0 then 1 else reflection axis

theorem parity_frameFor (axis : ι) (b : ZMod 2) : parity (frameFor axis b) = b := by
  have h : b = 0 ∨ b = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b
  rcases h with rfl | rfl <;> simp [frameFor, parity_one, parity_reflection]

theorem parity_zero_iff (A : Matrix.GeneralLinearGroup ι ℝ) :
    parity A = 0 ↔ 0 < ((Matrix.GeneralLinearGroup.det A : ℝˣ) : ℝ) := by
  unfold parity
  split <;> simp_all

/-- Positive-rank matrices: the actual class vanishes iff actual matrices can
make every admitted edge transition have strictly positive determinant. -/
theorem class_zero_iff_positive_matrices (axis : ι) (g : Transitions K ι) :
    orientationClass g = Quotient.mk _ (zeroCycle K) ↔
      ∃ h : V → Matrix.GeneralLinearGroup ι ℝ, ∀ i j, K.edge i j →
        0 < ((Matrix.GeneralLinearGroup.det ((changeFrames g h).matrix i j) : ℝˣ) : ℝ) := by
  rw [orientationClass, class_zero_iff_trivializable]
  constructor
  · rintro ⟨b, hb⟩
    let h := fun i => frameFor axis (b i)
    refine ⟨h, fun i j he => (parity_zero_iff _).mp ?_⟩
    change (orientationCycle (changeFrames g h)).val i j = 0
    simpa only [cycle_changeFrames, h, parity_frameFor] using hb i j he
  · rintro ⟨h, hh⟩
    refine ⟨fun i => parity (h i), fun i j he => ?_⟩
    rw [← cycle_changeFrames]
    exact (parity_zero_iff _).mpr (hh i j he)

variable {X : Type*} [TopologicalSpace X]

/-- The nerve records nonempty real intersections, with the inherited vertex order. -/
def nerve (U : V → Set X) : ThreeSkeleton V where
  edge i j := i < j ∧ ∃ x, x ∈ U i ∧ x ∈ U j
  triangle i j k := i < j ∧ j < k ∧ ∃ x, x ∈ U i ∧ x ∈ U j ∧ x ∈ U k
  tetrahedron i j k l := i < j ∧ j < k ∧ k < l ∧ ∃ x, x ∈ U i ∧ x ∈ U j ∧ x ∈ U k ∧ x ∈ U l
  edge_increasing := fun h => h.1
  triangle01 := by rintro i j k ⟨a, _, x, hi, hj, _⟩; exact ⟨a,x,hi,hj⟩
  triangle02 := by rintro i j k ⟨a,b,x,hi,_,hk⟩; exact ⟨a.trans b,x,hi,hk⟩
  triangle12 := by rintro i j k ⟨_,b,x,_,hj,hk⟩; exact ⟨b,x,hj,hk⟩
  tetra012 := by rintro i j k l ⟨a,b,_,x,hi,hj,hk,_⟩; exact ⟨a,b,x,hi,hj,hk⟩
  tetra013 := by rintro i j k l ⟨a,b,c,x,hi,hj,_,hl⟩; exact ⟨a,b.trans c,x,hi,hj,hl⟩
  tetra023 := by rintro i j k l ⟨a,b,c,x,hi,_,hk,hl⟩; exact ⟨a.trans b,c,x,hi,hk,hl⟩
  tetra123 := by rintro i j k l ⟨_,b,c,x,_,hj,hk,hl⟩; exact ⟨b,c,x,hj,hk,hl⟩

/-- Continuous transition matrices on a genuine open cover. Pairwise intersections
need only be preconnected wherever occupied. -/
structure CoverData (U : V → Set X) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ x, ∃ i, x ∈ U i
  connected : ∀ i j, IsPreconnected (U i ∩ U j)
  matrix : ∀ i j, (U i ∩ U j : Set X) → Matrix.GeneralLinearGroup ι ℝ
  continuous : ∀ i j, Continuous fun x => (matrix i j x : Matrix ι ι ℝ)
  cocycle : ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
    matrix i j ⟨x,hi,hj⟩ * matrix j k ⟨x,hj,hk⟩ = matrix i k ⟨x,hi,hk⟩

variable {U : V → Set X}

/-- Empty overlaps contribute no edge. On occupied overlaps choose a point. -/
noncomputable def sampled (g : CoverData U ι) (i j : V) : ZMod 2 := by
  classical
  exact if h : (U i ∩ U j).Nonempty then parity (g.matrix i j ⟨h.choose,h.choose_spec⟩) else 0

omit [LinearOrder V] in
/-- The choice can be erased in favour of any actual point of the intersection. -/
theorem sampled_at (g : CoverData U ι) (i j : V) (x : (U i ∩ U j : Set X)) :
    sampled g i j = parity (g.matrix i j x) := by
  classical
  have hx : (U i ∩ U j).Nonempty := ⟨x.val,x.property⟩
  letI : PreconnectedSpace (U i ∩ U j : Set X) := isPreconnected_iff_preconnectedSpace.mp (g.connected i j)
  simp only [sampled, dif_pos hx]
  exact overlap_parity_constant _ (g.continuous i j) _ _

/-- Sample all three edges at the same triple-intersection point before taking signs. -/
noncomputable def coverCycle (g : CoverData U ι) : Cycle1 (R := ZMod 2) (nerve U) :=
  ⟨sampled g, by
    rintro i j k ⟨_,_,x,hi,hj,hk⟩
    change sampled g j k - sampled g i k + sampled g i j = 0
    rw [sampled_at g j k ⟨x,hj,hk⟩, sampled_at g i k ⟨x,hi,hk⟩,
      sampled_at g i j ⟨x,hi,hj⟩, ← g.cocycle i j k x hi hj hk, parity_mul]
    abel⟩

/-- The orientation class of the actual overlap data in the cohomology of their nerve. -/
noncomputable def coverClass (g : CoverData U ι) : H1 (R := ZMod 2) (nerve U) :=
  Quotient.mk _ (coverCycle g)

/-- Vanishing has a geometric sign criterion at *every point* of every occupied ordered overlap. -/
theorem coverClass_zero_iff (g : CoverData U ι) :
    coverClass g = Quotient.mk _ (zeroCycle (nerve U)) ↔
    ∃ b : V → ZMod 2, ∀ i j, i < j → ∀ x : (U i ∩ U j : Set X),
      b i + parity (g.matrix i j x) - b j = 0 := by
  rw [coverClass, class_zero_iff_trivializable]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun i j hij x => ?_⟩
    have he : (nerve U).edge i j := ⟨hij,x.val,x.property⟩
    have hh := hb i j he
    change b i + sampled g i j - b j = 0 at hh
    simpa only [sampled_at g i j x] using hh
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    rintro i j ⟨hij,x,hi,hj⟩
    change b i + sampled g i j - b j = 0
    rw [sampled_at g i j ⟨x,hi,hj⟩]
    exact hb i j hij _

end TopoAtlas.MatrixOrientation
