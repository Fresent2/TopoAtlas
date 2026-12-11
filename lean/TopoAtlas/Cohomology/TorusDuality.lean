import TopoAtlas.Cohomology.TorusCohomology

/-!
# A genuine nondegenerate cup pairing on a finite complex

The result is about the actual H¹ and H² quotients of the displayed nine-vertex
complex. Nondegeneracy follows from the explicit cohomology classification;
it is not supplied as an axiom or a perfect-pairing field in a structure.
A geometric identification of this complex with a topological torus, and
Poincare duality for general manifolds, remain separate comparison tasks.
-/

namespace TopoAtlas.Cohomology.TorusExample

open LowDegree

/-- The vertical coordinate class also has square with zero trace. -/
theorem trace_beta_square : trace (cup11 beta.val beta.val) = 0 := by decide

/-- Pair cohomology classes by cup product and actual face evaluation. -/
def cupPairing (a b : H1 (R := ZMod 2) complex) : ZMod 2 :=
  traceClass (cupClass complex a b)

/-- The computed pairing matrix in the explicitly constructed coordinate classes. -/
theorem cupPairing_basis (p q : ZMod 2 × ZMod 2) :
    cupPairing (basisClass p) (basisClass q) = p.1 * q.2 + p.2 * q.1 := by
  change traceClass (cupClass complex
    (addH1 complex (smulH1 complex p.1 (Quotient.mk _ alpha))
      (smulH1 complex p.2 (Quotient.mk _ beta)))
    (addH1 complex (smulH1 complex q.1 (Quotient.mk _ alpha))
      (smulH1 complex q.2 (Quotient.mk _ beta)))) = _
  simp only [cup_add_left, cup_add_right, cup_smul_left, cup_smul_right,
    traceClass_add, traceClass_smul]
  change q.1 * (p.1 * trace (cup11 alpha.val alpha.val) +
      p.2 * trace (cup11 beta.val alpha.val)) +
    q.2 * (p.1 * trace (cup11 alpha.val beta.val) +
      p.2 * trace (cup11 beta.val beta.val)) = _
  rw [trace_alpha_square, trace_alpha_cup_beta, trace_beta_cup_alpha, trace_beta_square]
  ring

/-- **Core pairing formula:** actual cohomology cup evaluation is the symplectic form. -/
theorem cupPairing_coordinates (a b : H1 (R := ZMod 2) complex) :
    cupPairing a b = (coordinatesH1 a).1 * (coordinatesH1 b).2 +
      (coordinatesH1 a).2 * (coordinatesH1 b).1 := by
  calc
    cupPairing a b = cupPairing (basisClass (coordinatesH1 a)) (basisClass (coordinatesH1 b)) := by
      rw [basisClass_coordinates, basisClass_coordinates]
    _ = _ := cupPairing_basis _ _

/-- The zero first cohomology class, represented by the zero canonical cocycle. -/
def zeroClass1 : H1 (R := ZMod 2) complex := basisClass (0,0)

/-- The zero class has zero periods. -/
theorem coordinates_zeroClass1 : coordinatesH1 zeroClass1 = (0,0) :=
  coordinates_basisClass (0,0)

/-- The actual cup pairing is symmetric over the mod-two coefficient field. -/
theorem cupPairing_symmetric (a b : H1 (R := ZMod 2) complex) :
    cupPairing a b = cupPairing b a := by
  rw [cupPairing_coordinates, cupPairing_coordinates]
  ring

/-- The actual cup pairing is alternating, including for all linear combinations. -/
theorem cupPairing_alternating (a : H1 (R := ZMod 2) complex) : cupPairing a a = 0 := by
  rw [cupPairing_coordinates]
  ring_nf
  have h2char : (2 : ZMod 2) = 0 := by decide
  simp [h2char]

/-- **Core finite-model duality:** every class annihilating all other classes is zero. -/
theorem cupPairing_nondegenerate (a : H1 (R := ZMod 2) complex)
    (h : ∀ b, cupPairing a b = 0) : a = zeroClass1 := by
  have hx := h (basisClass (0,1))
  have hy := h (basisClass (1,0))
  rw [cupPairing_coordinates, coordinates_basisClass] at hx hy
  simp only [mul_one, mul_zero, add_zero, zero_add] at hx hy
  apply h1Equiv.injective
  change coordinatesH1 a = coordinatesH1 zeroClass1
  rw [coordinates_zeroClass1]
  exact Prod.ext hx hy

/-- Right nondegeneracy follows for the actual cohomology pairing. -/
theorem cupPairing_right_nondegenerate (b : H1 (R := ZMod 2) complex)
    (h : ∀ a, cupPairing a b = 0) : b = zeroClass1 := by
  apply cupPairing_nondegenerate b
  intro a
  rw [cupPairing_symmetric]
  exact h a

/-- Every nonzero class has a cup partner evaluating to one. -/
theorem nonzero_has_cup_partner (a : H1 (R := ZMod 2) complex) (h : a ≠ zeroClass1) :
    ∃ b, cupPairing a b = 1 := by
  have hnot : ¬ ∀ b, cupPairing a b = 0 := by
    intro hall
    exact h (cupPairing_nondegenerate a hall)
  obtain ⟨b, hb⟩ := not_forall.mp hnot
  refine ⟨b, ?_⟩
  have h01 : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  exact h01 _ hb

/-- Horizontal square is genuinely zero as a class, not only zero under one functional. -/
theorem alpha_square_zero :
    cupClass complex (Quotient.mk _ alpha) (Quotient.mk _ alpha) = Quotient.mk _ zeroCycle2 := by
  apply traceClass_injective
  change trace (cup11 alpha.val alpha.val) = trace 0
  rw [trace_alpha_square, trace_zero]

/-- Vertical square is genuinely zero as a cohomology class. -/
theorem beta_square_zero :
    cupClass complex (Quotient.mk _ beta) (Quotient.mk _ beta) = Quotient.mk _ zeroCycle2 := by
  apply traceClass_injective
  change trace (cup11 beta.val beta.val) = trace 0
  rw [trace_beta_square, trace_zero]

/-- The product of the two coordinate generators is the generator of H². -/
theorem alpha_cup_beta_generator :
    cupClass complex (Quotient.mk _ alpha) (Quotient.mk _ beta) = Quotient.mk _ fundamentalDual := by
  apply traceClass_injective
  change trace (cup11 alpha.val beta.val) = trace fundamentalDual.val
  rw [trace_alpha_cup_beta, trace_fundamentalDual]

/-- There are exactly four first cohomology classes in this finite model. -/
theorem h1_ncard : Nat.card (H1 (R := ZMod 2) complex) = 4 := by
  rw [Nat.card_congr h1Equiv, Nat.card_eq_fintype_card]
  decide

/-- There are exactly two second cohomology classes in this finite model. -/
theorem h2_ncard : Nat.card (H2 (R := ZMod 2) complex) = 2 := by
  rw [Nat.card_congr h2Equiv, Nat.card_eq_fintype_card]
  decide

end TopoAtlas.Cohomology.TorusExample
