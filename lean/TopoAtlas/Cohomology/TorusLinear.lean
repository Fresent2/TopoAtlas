import TopoAtlas.Cohomology.GeneralModule
import TopoAtlas.Cohomology.TorusGeneralBridge
import Mathlib.Tactic.FinCases

/-!
# Complete module classification of the nine-vertex cohomology

The general cohomology modules are classified in every degree: H⁰ and H²
are F₂, H¹ is F₂², and all higher degrees vanish. The degree-one and
degree-two classifications preserve the actual quotient operations.
-/

namespace TopoAtlas.Cohomology.TorusBridge

open General

/-- Skeleton transport preserves actual H¹ addition. -/
theorem transportH1_add {K L : LowDegree.ThreeSkeleton (Fin 9)} (h : K = L)
    (a b : LowDegree.H1 (R := ZMod 2) K) :
    transportH1 h (LowDegree.addH1 K a b) =
      LowDegree.addH1 L (transportH1 h a) (transportH1 h b) := by cases h; rfl

/-- Skeleton transport preserves actual H¹ scalar multiplication. -/
theorem transportH1_smul {K L : LowDegree.ThreeSkeleton (Fin 9)} (h : K = L)
    (r : ZMod 2) (a : LowDegree.H1 (R := ZMod 2) K) :
    transportH1 h (LowDegree.smulH1 K r a) =
      LowDegree.smulH1 L r (transportH1 h a) := by cases h; rfl

/-- Skeleton transport preserves actual H² addition. -/
theorem transportH2_add {K L : LowDegree.ThreeSkeleton (Fin 9)} (h : K = L)
    (a b : LowDegree.H2 (R := ZMod 2) K) :
    transportH2 h (LowDegree.addH2 K a b) =
      LowDegree.addH2 L (transportH2 h a) (transportH2 h b) := by cases h; rfl

/-- Skeleton transport preserves actual H² scalar multiplication. -/
theorem transportH2_smul {K L : LowDegree.ThreeSkeleton (Fin 9)} (h : K = L)
    (r : ZMod 2) (a : LowDegree.H2 (R := ZMod 2) K) :
    transportH2 h (LowDegree.smulH2 K r a) =
      LowDegree.smulH2 L r (transportH2 h a) := by cases h; rfl

/-- General-to-concrete comparison preserves addition in degree one. -/
theorem concreteH1_add (a b : H (R := ZMod 2) orderedComplex 1) :
    concreteH1Equiv (a+b) = LowDegree.addH1 TorusExample.complex (concreteH1Equiv a) (concreteH1Equiv b) := by
  change transportH1 lowSkeleton_eq (Comparison.readH1 orderedComplex (a+b)) = _
  have hr : Comparison.readH1 orderedComplex (a+b) =
      LowDegree.addH1 (Comparison.lowSkeleton orderedComplex)
        (Comparison.readH1 orderedComplex a) (Comparison.readH1 orderedComplex b) := by
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    rfl
  rw [hr, transportH1_add]
  rfl

/-- General-to-concrete comparison preserves the scalar action in degree one. -/
theorem concreteH1_smul (r : ZMod 2) (a : H (R := ZMod 2) orderedComplex 1) :
    concreteH1Equiv (r • a) = LowDegree.smulH1 TorusExample.complex r (concreteH1Equiv a) := by
  change transportH1 lowSkeleton_eq (Comparison.readH1 orderedComplex (r • a)) = _
  have hr : Comparison.readH1 orderedComplex (r • a) =
      LowDegree.smulH1 (Comparison.lowSkeleton orderedComplex) r (Comparison.readH1 orderedComplex a) := by
    refine Quotient.inductionOn a ?_
    intro a
    rfl
  rw [hr, transportH1_smul]
  rfl

/-- General-to-concrete comparison preserves addition in degree two. -/
theorem concreteH2_add (a b : H (R := ZMod 2) orderedComplex 2) :
    concreteH2Equiv (a+b) = LowDegree.addH2 TorusExample.complex (concreteH2Equiv a) (concreteH2Equiv b) := by
  change transportH2 lowSkeleton_eq (Comparison.readH2 orderedComplex (a+b)) = _
  have hr : Comparison.readH2 orderedComplex (a+b) =
      LowDegree.addH2 (Comparison.lowSkeleton orderedComplex)
        (Comparison.readH2 orderedComplex a) (Comparison.readH2 orderedComplex b) := by
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    rfl
  rw [hr, transportH2_add]
  rfl

/-- General-to-concrete comparison preserves the scalar action in degree two. -/
theorem concreteH2_smul (r : ZMod 2) (a : H (R := ZMod 2) orderedComplex 2) :
    concreteH2Equiv (r • a) = LowDegree.smulH2 TorusExample.complex r (concreteH2Equiv a) := by
  change transportH2 lowSkeleton_eq (Comparison.readH2 orderedComplex (r • a)) = _
  have hr : Comparison.readH2 orderedComplex (r • a) =
      LowDegree.smulH2 (Comparison.lowSkeleton orderedComplex) r (Comparison.readH2 orderedComplex a) := by
    refine Quotient.inductionOn a ?_
    intro a
    rfl
  rw [hr, transportH2_smul]
  rfl

/-- **Module classification:** the actual general H¹ is linearly equivalent to F₂². -/
def generalH1LinearEquiv : H (R := ZMod 2) orderedComplex 1 ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 where
  toEquiv := generalH1Equiv
  map_add' a b := by
    change TorusExample.coordinatesH1 (concreteH1Equiv (a+b)) = _
    rw [concreteH1_add, TorusExample.coordinates_add]
    rfl
  map_smul' r a := by
    change TorusExample.coordinatesH1 (concreteH1Equiv (r • a)) = _
    rw [concreteH1_smul, TorusExample.coordinates_smul]
    rfl

/-- **Module classification:** the actual general H² is linearly equivalent to F₂. -/
def generalH2LinearEquiv : H (R := ZMod 2) orderedComplex 2 ≃ₗ[ZMod 2] ZMod 2 where
  toEquiv := generalH2Equiv
  map_add' a b := by
    change TorusExample.traceClass (concreteH2Equiv (a+b)) = _
    rw [concreteH2_add, TorusExample.traceClass_add]
    rfl
  map_smul' r a := by
    change TorusExample.traceClass (concreteH2Equiv (r • a)) = _
    rw [concreteH2_smul, TorusExample.traceClass_smul]
    rfl

/-- Every named vertex occurs in a genuine face of the finite complex. -/
theorem vertex_simplex (i : Fin 9) : orderedComplex.simplex [i] := by
  change ∃ t : Fin 18, [i].Sublist (facetList t)
  revert i
  decide

/-- A closed zero-cochain takes equal values at the endpoints of an actual edge. -/
theorem zero_cycle_edge {R : Type*} [CommRing R]
    (a : Cycle (R := R) orderedComplex 0) (i j : Fin 9) (h : TorusExample.edge i j) :
    a.val [i] = a.val [j] := by
  have he := a.property [i,j] ((edge_iff i j).mpr h) rfl
  rw [Comparison.delta_pair] at he
  exact (sub_eq_zero.mp he).symm

/-- The explicit spanning tree makes every closed zero-cochain constant on all vertices. -/
theorem zero_cycle_constant {R : Type*} [CommRing R]
    (a : Cycle (R := R) orderedComplex 0) (i : Fin 9) : a.val [i] = a.val [0] := by
  have e01 := zero_cycle_edge a 0 1 (by rw [TorusExample.edge_iff_mem]; decide)
  have e02 := zero_cycle_edge a 0 2 (by rw [TorusExample.edge_iff_mem]; decide)
  have e03 := zero_cycle_edge a 0 3 (by rw [TorusExample.edge_iff_mem]; decide)
  have e04 := zero_cycle_edge a 0 4 (by rw [TorusExample.edge_iff_mem]; decide)
  have e15 := zero_cycle_edge a 1 5 (by rw [TorusExample.edge_iff_mem]; decide)
  have e06 := zero_cycle_edge a 0 6 (by rw [TorusExample.edge_iff_mem]; decide)
  have e17 := zero_cycle_edge a 1 7 (by rw [TorusExample.edge_iff_mem]; decide)
  have e08 := zero_cycle_edge a 0 8 (by rw [TorusExample.edge_iff_mem]; decide)
  fin_cases i
  · rfl
  · exact e01.symm
  · exact e02.symm
  · exact e03.symm
  · exact e04.symm
  · exact e15.symm.trans e01.symm
  · exact e06.symm
  · exact e17.symm.trans e01.symm
  · exact e08.symm

/-- Evaluation of an ordinary H⁰ class at vertex zero is well-defined. -/
def evaluateH0 {R : Type*} [CommRing R] : H (R := R) orderedComplex 0 →ₗ[R] R where
  toFun := Quotient.lift (fun a => a.val [0]) (by
    intro a b h
    exact (related_zero_iff orderedComplex a b).mp h 0 (vertex_simplex 0))
  map_add' a b := by refine Quotient.inductionOn₂ a b ?_; intro a b; rfl
  map_smul' r a := by refine Quotient.inductionOn a ?_; intro a; rfl

/-- **Ordinary H⁰ classification:** the finite complex is connected and H⁰ is the coefficient ring. -/
def generalH0LinearEquiv {R : Type*} [CommRing R] :
    H (R := R) orderedComplex 0 ≃ₗ[R] R where
  toFun := evaluateH0
  invFun r := r • unitClass orderedComplex
  left_inv a := by
    refine Quotient.inductionOn a ?_
    intro a
    apply Quotient.sound
    apply related_of_agree orderedComplex 0
    intro s _ hn
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hn
    change a.val [0] * 1 = a.val [i]
    rw [mul_one, zero_cycle_constant a i]
  right_inv r := by change r * 1 = r; exact mul_one r
  map_add' := evaluateH0.map_add
  map_smul' := evaluateH0.map_smul

/-- Every actual simplex has at most three vertices. -/
theorem simplex_length_le_three {s : List (Fin 9)} (h : orderedComplex.simplex s) : s.length ≤ 3 := by
  obtain ⟨t, ht⟩ := h
  have hh := ht.length_le
  simpa only [facetList, List.length_cons, List.length_nil] using hh

/-- **All higher groups vanish:** degree n≥3 has only the zero cohomology class. -/
theorem higher_class_eq_zero {R : Type*} [CommRing R] (n : ℕ) (hn : 3 ≤ n)
    (a : H (R := R) orderedComplex n) : a = 0 := by
  refine Quotient.inductionOn a ?_
  intro a
  apply Quotient.sound
  apply related_of_agree orderedComplex n
  intro s hs hl
  have hh := simplex_length_le_three hs
  omega

end TopoAtlas.Cohomology.TorusBridge
