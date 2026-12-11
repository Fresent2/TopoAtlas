import TopoAtlas.Cohomology.TorusCertificates

/-!
# Cohomology classification of the explicit nine-vertex complex

Horizontal and vertical cycle evaluations give an actual bijection H¹ ≃ F₂².
The inverse is the class of x·alpha + y·beta. In degree two, total face trace
gives H² ≃ F₂. These classifications are proved using the explicit primitive
identities, not by importing a rank result or assuming Poincare duality.
-/

namespace TopoAtlas.Cohomology.TorusExample

open LowDegree
open scoped BigOperators

/-- Horizontal cycle evaluation is unchanged by adding a coboundary. -/
theorem coordinateX_respects {a b : Cycle1 (R := ZMod 2) complex}
    (h : Related1 complex a b) : coordinateX a.val = coordinateX b.val := by
  obtain ⟨f, hf⟩ := h
  have h01 := hf 0 1 ((edge_iff_mem 0 1).mpr ⟨0, rfl⟩)
  have h12 := hf 1 2 ((edge_iff_mem 1 2).mpr ⟨6, rfl⟩)
  have h02 := hf 0 2 ((edge_iff_mem 0 2).mpr ⟨1, rfl⟩)
  dsimp [delta0] at h01 h12 h02
  unfold coordinateX
  linear_combination h01 + h12 - h02

/-- Vertical cycle evaluation is unchanged by adding a coboundary. -/
theorem coordinateY_respects {a b : Cycle1 (R := ZMod 2) complex}
    (h : Related1 complex a b) : coordinateY a.val = coordinateY b.val := by
  obtain ⟨f, hf⟩ := h
  have h03 := hf 0 3 ((edge_iff_mem 0 3).mpr ⟨2, rfl⟩)
  have h36 := hf 3 6 ((edge_iff_mem 3 6).mpr ⟨17, rfl⟩)
  have h06 := hf 0 6 ((edge_iff_mem 0 6).mpr ⟨4, rfl⟩)
  dsimp [delta0] at h03 h36 h06
  unfold coordinateY
  linear_combination h03 + h36 - h06

/-- Every one-cocycle is cohomologous to its two-period normal form. -/
theorem cocycle_related_basis (a : Cycle1 (R := ZMod 2) complex) :
    Related1 complex a (basisCycle (coordinateX a.val) (coordinateY a.val)) := by
  refine ⟨normalizingPrimitive a.val, ?_⟩
  intro i j h
  obtain ⟨t, ht⟩ := (edge_iff_mem i j).mp h
  have he := normalization_on_edges a t
  simpa only [ht, residual] using he

/-- The horizontal coordinate of the canonical representative is its first coefficient. -/
theorem coordinateX_basis (x y : ZMod 2) : coordinateX (basisCycle x y).val = x := by
  change (x * 1 + y * 0) + (x * 1 + y * 0) - (x * 1 + y * 0) = x
  ring

/-- The vertical coordinate of the canonical representative is its second coefficient. -/
theorem coordinateY_basis (x y : ZMod 2) : coordinateY (basisCycle x y).val = y := by
  change (x * 0 + y * 1) + (x * 0 + y * 1) - (x * 0 + y * 1) = y
  ring

/-- The pair of periods is a well-defined function on first cohomology. -/
def coordinatesH1 : H1 (R := ZMod 2) complex → ZMod 2 × ZMod 2 :=
  Quotient.lift (fun a => (coordinateX a.val, coordinateY a.val)) (by
    intro a b h
    exact Prod.ext (coordinateX_respects h) (coordinateY_respects h))

/-- The cohomology class with prescribed periods. -/
def basisClass (p : ZMod 2 × ZMod 2) : H1 (R := ZMod 2) complex :=
  Quotient.mk _ (basisCycle p.1 p.2)

/-- Constructing a class and evaluating its periods recovers both coefficients. -/
theorem coordinates_basisClass (p : ZMod 2 × ZMod 2) : coordinatesH1 (basisClass p) = p := by
  change (coordinateX (basisCycle p.1 p.2).val, coordinateY (basisCycle p.1 p.2).val) = p
  rw [coordinateX_basis, coordinateY_basis]

/-- Every first cohomology class equals the class reconstructed from its periods. -/
theorem basisClass_coordinates (q : H1 (R := ZMod 2) complex) :
    basisClass (coordinatesH1 q) = q := by
  refine Quotient.inductionOn q ?_
  intro a
  apply Quotient.sound
  exact related1_symm complex (cocycle_related_basis a)

/-- **Core finite-model theorem:** first cohomology is exactly two mod-two coordinates. -/
def h1Equiv : H1 (R := ZMod 2) complex ≃ ZMod 2 × ZMod 2 where
  toFun := coordinatesH1
  invFun := basisClass
  left_inv := basisClass_coordinates
  right_inv := coordinates_basisClass

/-- The period classification respects the previously constructed quotient addition. -/
theorem coordinates_add (a b : H1 (R := ZMod 2) complex) :
    coordinatesH1 (addH1 complex a b) = coordinatesH1 a + coordinatesH1 b := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply Prod.ext
  · change coordinateX (a.val + b.val) = coordinateX a.val + coordinateX b.val
    simp only [coordinateX, Pi.add_apply]
    ring
  · change coordinateY (a.val + b.val) = coordinateY a.val + coordinateY b.val
    simp only [coordinateY, Pi.add_apply]
    ring

/-- The period classification respects scalar multiplication. -/
theorem coordinates_smul (r : ZMod 2) (a : H1 (R := ZMod 2) complex) :
    coordinatesH1 (smulH1 complex r a) = r • coordinatesH1 a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply Prod.ext
  · change coordinateX (fun i j => r * a.val i j) = r * coordinateX a.val
    simp only [coordinateX]
    ring
  · change coordinateY (fun i j => r * a.val i j) = r * coordinateY a.val
    simp only [coordinateY]
    ring

/-- Every two-cocycle is cohomologous to its trace times the single-face generator. -/
theorem cocycle2_related_trace (b : Cycle2 (R := ZMod 2) complex) :
    Related2 complex b (smulCycle2 complex (trace b.val) fundamentalDual) := by
  refine ⟨tracePrimitive b.val, ?_⟩
  rintro i j k ⟨t, ht⟩
  have he := trace_normalization_on_faces b.val t
  simpa only [ht, smulCycle2] using he

/-- The single-face generator has trace one. -/
theorem trace_fundamentalDual : trace fundamentalDual.val = 1 := by decide

/-- Trace is additive on arbitrary two-cochains. -/
theorem trace_add (a b : C2 (Fin 9) (ZMod 2)) : trace (a + b) = trace a + trace b := by
  simp only [trace, Pi.add_apply, Finset.sum_add_distrib]

/-- Trace is homogeneous on arbitrary two-cochains. -/
theorem trace_smul (r : ZMod 2) (a : C2 (Fin 9) (ZMod 2)) :
    trace (fun i j k => r * a i j k) = r * trace a := by
  simp only [trace, Finset.mul_sum]

/-- The second cohomology class with prescribed total face trace. -/
def traceBasisClass (r : ZMod 2) : H2 (R := ZMod 2) complex :=
  Quotient.mk _ (smulCycle2 complex r fundamentalDual)

/-- Evaluation recovers the coefficient of the single-face class. -/
theorem trace_traceBasisClass (r : ZMod 2) : traceClass (traceBasisClass r) = r := by
  change trace (fun i j k => r * fundamentalDual.val i j k) = r
  rw [trace_smul, trace_fundamentalDual, mul_one]

/-- Every second cohomology class is reconstructed from its trace. -/
theorem traceBasisClass_trace (q : H2 (R := ZMod 2) complex) :
    traceBasisClass (traceClass q) = q := by
  refine Quotient.inductionOn q ?_
  intro b
  apply Quotient.sound
  exact related2_symm complex (cocycle2_related_trace b)

/-- **Core finite-model theorem:** second cohomology has exactly one mod-two coordinate. -/
def h2Equiv : H2 (R := ZMod 2) complex ≃ ZMod 2 where
  toFun := traceClass
  invFun := traceBasisClass
  left_inv := traceBasisClass_trace
  right_inv := trace_traceBasisClass

/-- Trace distinguishes all second cohomology classes, not only the exhibited example. -/
theorem traceClass_injective : Function.Injective traceClass := h2Equiv.injective

/-- Trace respects quotient addition. -/
theorem traceClass_add (a b : H2 (R := ZMod 2) complex) :
    traceClass (addH2 complex a b) = traceClass a + traceClass b := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  exact trace_add a.val b.val

/-- Trace respects quotient scalar multiplication. -/
theorem traceClass_smul (r : ZMod 2) (a : H2 (R := ZMod 2) complex) :
    traceClass (smulH2 complex r a) = r * traceClass a := by
  refine Quotient.inductionOn a ?_
  intro a
  exact trace_smul r a.val

end TopoAtlas.Cohomology.TorusExample
