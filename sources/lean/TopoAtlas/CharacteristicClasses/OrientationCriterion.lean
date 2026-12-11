import TopoAtlas.CharacteristicClasses.MatrixOrientation

/-! Pointwise orientation criterion and a nonzero GL₁ example on a three-edge nerve. -/
namespace TopoAtlas.MatrixOrientation
open TopoAtlas.Cohomology.LowDegree TopoAtlas.OrientationGauge
variable {ι V X : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder V] [TopologicalSpace X] {U : V → Set X}

/-- The nerve class vanishes iff actual chartwise constant matrices make every pointwise
transition orientation-preserving. Reflections realize the required sign on any fixed axis. -/
theorem coverClass_positive_iff (g : CoverData U ι) (axis : ι) :
    coverClass g = Quotient.mk _ (zeroCycle (nerve U)) ↔
    ∃ h : V → Matrix.GeneralLinearGroup ι ℝ, ∀ i j, i < j → ∀ x : (U i ∩ U j : Set X),
      0 < ((Matrix.GeneralLinearGroup.det (h i * g.matrix i j x * (h j)⁻¹) : ℝˣ) : ℝ) := by
  rw [coverClass_zero_iff]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨fun i => frameFor axis (b i), fun i j hij x => (parity_zero_iff _).mp ?_⟩
    simpa only [parity_mul,parity_inv,parity_frameFor,sub_eq_add_neg] using hb i j hij x
  · rintro ⟨h,hh⟩
    refine ⟨fun i => parity (h i),fun i j hij x => ?_⟩
    simpa only [parity_mul,parity_inv,sub_eq_add_neg] using (parity_zero_iff _).mpr (hh i j hij x)

/-- Continuous local frame changes can vary over the chart, including their full matrix entries. -/
structure Frames (U : V → Set X) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  atChart : ∀ i, U i → Matrix.GeneralLinearGroup ι ℝ
  continuous : ∀ i, Continuous fun x => (atChart i x : Matrix ι ι ℝ)

noncomputable def frameBit (h : Frames U ι) (i : V) : ZMod 2 := by
  classical
  exact if hx : (U i).Nonempty then parity (h.atChart i ⟨hx.choose,hx.choose_spec⟩) else 0

omit [LinearOrder V] in
theorem frameBit_at (g : CoverData U ι) (h : Frames U ι) (i : V) (x : U i) :
    frameBit h i = parity (h.atChart i x) := by
  classical
  letI : PreconnectedSpace (U i) := isPreconnected_iff_preconnectedSpace.mp (by simpa using g.connected i i)
  simp only [frameBit,dif_pos (show (U i).Nonempty from ⟨x.val,x.property⟩)]
  exact overlap_parity_constant _ (h.continuous i) _ _

/-- Actual continuous changes of chart frames preserve the cohomology class. -/
theorem coverClass_change (g g' : CoverData U ι) (h : Frames U ι)
    (hg : ∀ i j (x : (U i ∩ U j : Set X)),
      g'.matrix i j x = h.atChart i ⟨x.val,x.property.1⟩ * g.matrix i j x * (h.atChart j ⟨x.val,x.property.2⟩)⁻¹) :
    coverClass g' = coverClass g := by
  apply Quotient.sound
  refine ⟨fun i => -frameBit h i,?_⟩
  rintro i j ⟨_,x,hi,hj⟩
  change sampled g' i j - sampled g i j = -frameBit h j - -frameBit h i
  rw [sampled_at g' i j ⟨x,hi,hj⟩, sampled_at g i j ⟨x,hi,hj⟩,
    hg,parity_mul,parity_mul,parity_inv,frameBit_at g h i ⟨x,hi⟩,frameBit_at g h j ⟨x,hj⟩]
  abel

/-- Three pairwise occupied edges with no triple intersection. -/
def circleNerve : ThreeSkeleton (Fin 3) where
  edge i j := i < j
  triangle _ _ _ := False
  tetrahedron _ _ _ _ := False
  edge_increasing := id
  triangle01 := False.elim
  triangle02 := False.elim
  triangle12 := False.elim
  tetra012 := False.elim
  tetra013 := False.elim
  tetra023 := False.elim
  tetra123 := False.elim

/-- A rank-one gluing with exactly one orientation-reversing edge. -/
noncomputable def oddGluing : Transitions circleNerve (Fin 1) where
  matrix i j := if i = 0 ∧ j = 2 then reflection (0 : Fin 1) else 1
  triangle_mul _ _ _ h := h.elim

theorem oddGluing_nonzero : orientationClass oddGluing ≠ Quotient.mk _ (zeroCycle circleNerve) := by
  intro h
  obtain ⟨b,hb⟩ := (class_zero_iff_trivializable circleNerve (orientationCycle oddGluing)).mp h
  have h01 := hb 0 1 (by decide : (0 : Fin 3) < 1)
  have h12 := hb 1 2 (by decide : (1 : Fin 3) < 2)
  have h02 := hb 0 2 (by decide : (0 : Fin 3) < 2)
  simp [gauge,orientationCycle,oddGluing,parity_one,parity_reflection] at h01 h12 h02
  have eqs : ∀ x y z : ZMod 2, x - y = 0 → y - z = 0 → x + 1 - z ≠ 0 := by decide
  exact eqs _ _ _ h01 h12 h02

end TopoAtlas.MatrixOrientation
