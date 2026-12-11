import TopoAtlas.Cohomology.GeneralNaturality
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Module structures on the actual supported cohomology quotients

The existing addition and scalar multiplication are retained definitionally.
This module bundles them as additive groups and modules, then exposes cup as a
bilinear map and simplicial pullback as a linear map. No new quotient or
replacement cohomology object is introduced.
-/

namespace TopoAtlas.Cohomology.General

variable {V W R : Type*} [LinearOrder V] [LinearOrder W] [CommRing R]
  (K : OrderedComplex V)

/-- The supported cocycle condition defines a genuine submodule of raw cochains. -/
def cycleSubmodule (n : ℕ) : Submodule R (RawCochain V R) where
  carrier := {a | ∀ s, K.simplex s → s.length = n+2 → delta a s = 0}
  zero_mem' := by intro s _ _; exact delta_zero s
  add_mem' := by
    intro a b ha hb s hs hn
    change delta (fun t => a t + b t) s = 0
    rw [delta_add, ha s hs hn, hb s hs hn, add_zero]
  smul_mem' := by
    intro r a ha s hs hn
    change delta (fun t => r * a t) s = 0
    rw [delta_const_mul, ha s hs hn, mul_zero]

instance cycleAddCommGroup (n : ℕ) : AddCommGroup (Cycle (R := R) K n) :=
  inferInstanceAs (AddCommGroup (cycleSubmodule (R := R) K n))

instance cycleModule (n : ℕ) : Module R (Cycle (R := R) K n) :=
  inferInstanceAs (Module R (cycleSubmodule (R := R) K n))

/-- The supported boundary relation is an additive congruence on actual cycles. -/
def cycleCongruence (n : ℕ) : AddCon (Cycle (R := R) K n) where
  toSetoid := cycleSetoid K n
  add' := fun ha hb => add_related K n ha hb

instance cohomologyAddCommGroup (n : ℕ) : AddCommGroup (H (R := R) K n) :=
  inferInstanceAs (AddCommGroup (cycleCongruence (R := R) K n).Quotient)

instance cohomologySMul (n : ℕ) : SMul R (H (R := R) K n) :=
  ⟨smulClass K n⟩

/-- The pre-existing explicit addition is the module's actual addition. -/
theorem addClass_eq_add (n : ℕ) (a b : H (R := R) K n) : addClass K n a b = a + b := rfl

/-- The pre-existing explicit scalar action is the module's actual scalar action. -/
theorem smulClass_eq_smul (n : ℕ) (r : R) (a : H (R := R) K n) :
    smulClass K n r a = r • a := rfl

/-- Projection from cycles to classes is an additive homomorphism. -/
def classAddHom (n : ℕ) : Cycle (R := R) K n →+ H (R := R) K n where
  toFun := Quotient.mk (cycleSetoid K n)
  map_zero' := rfl
  map_add' := fun _ _ => rfl

instance cohomologyModule (n : ℕ) : Module R (H (R := R) K n) :=
  Function.Surjective.module R (classAddHom K n) (fun a => Quotient.exists_rep a)
    (fun _ _ => rfl)

/-- Projection to actual cohomology is linear, with the original quotient map. -/
def classLinearMap (n : ℕ) : Cycle (R := R) K n →ₗ[R] H (R := R) K n where
  toFun := Quotient.mk (cycleSetoid K n)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Every actual cohomology class has a cycle representative. -/
theorem classLinearMap_surjective (n : ℕ) : Function.Surjective (classLinearMap (R := R) K n) :=
  fun a => Quotient.exists_rep a

/-- Supported boundaries form a submodule of actual cycles; the primitive vanishes on []. -/
def boundarySubmodule (n : ℕ) : Submodule R (Cycle (R := R) K n) where
  carrier := {a | ∃ u : RawCochain V R, u [] = 0 ∧
    ∀ s, K.simplex s → s.length = n+1 → a.val s = delta u s}
  zero_mem' := by
    refine ⟨fun _ => 0, rfl, ?_⟩
    intro s _ _
    exact (delta_zero s).symm
  add_mem' := by
    rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    refine ⟨fun s => u s + v s, by change u [] + v [] = 0; rw [hu, hv, add_zero], ?_⟩
    intro s hs hn
    change a.val s + b.val s = _
    rw [delta_add, ha s hs hn, hb s hs hn]
  smul_mem' := by
    rintro r a ⟨u, hu, ha⟩
    refine ⟨fun s => r * u s, by change r * u [] = 0; rw [hu, mul_zero], ?_⟩
    intro s hs hn
    change r * a.val s = _
    rw [delta_const_mul, ha s hs hn]

/-- A cycle projects to zero exactly when it has a supported normalized primitive. -/
theorem class_eq_zero_iff (n : ℕ) (a : Cycle (R := R) K n) :
    classLinearMap K n a = 0 ↔ a ∈ boundarySubmodule K n := by
  constructor
  · intro h
    have hr : Related K n a 0 := Quotient.exact h
    obtain ⟨u, hu, hr⟩ := hr
    refine ⟨u, hu, ?_⟩
    intro s hs hn
    have hh := hr s hs hn
    change a.val s - 0 = delta u s at hh
    simpa only [sub_zero] using hh
  · rintro ⟨u, hu, ha⟩
    apply Quotient.sound
    refine ⟨u, hu, ?_⟩
    intro s hs hn
    change a.val s - 0 = delta u s
    rw [sub_zero, ha s hs hn]

/-- The actual quotient projection has exactly the explicit boundary submodule as kernel. -/
theorem classLinearMap_ker (n : ℕ) :
    LinearMap.ker (classLinearMap (R := R) K n) = boundarySubmodule K n := by
  ext a
  exact class_eq_zero_iff K n a

/-- The supported setoid quotient agrees linearly with the usual submodule quotient. -/
noncomputable def supportedQuotientEquiv (n : ℕ) :
    (Cycle (R := R) K n ⧸ boundarySubmodule K n) ≃ₗ[R] H (R := R) K n :=
  (Submodule.quotEquivOfEq _ _ (classLinearMap_ker K n).symm).trans
    ((classLinearMap K n).quotKerEquivOfSurjective (classLinearMap_surjective K n))

/-- The ordinary cup product, bundled as an actual bilinear map in all degrees. -/
def cupBilinear (p q : ℕ) : H (R := R) K p →ₗ[R] H (R := R) K q →ₗ[R] H (R := R) K (p+q) where
  toFun a :=
    { toFun := cupClass K p q a
      map_add' := cup_add_right K p q a
      map_smul' := fun r b => cup_smul_right K p q r a b }
  map_add' a b := by ext c; exact cup_add_left K p q a b c
  map_smul' r a := by ext b; exact cup_smul_left K p q r a b

/-- Degree reindexing is a linear equivalence, not a change of cohomology. -/
def reindexLinearEquiv {m n : ℕ} (h : m = n) : H (R := R) K m ≃ₗ[R] H (R := R) K n := by
  subst n
  exact LinearEquiv.refl R (H (R := R) K m)

/-- The linear reindexing uses the already established explicit transport on classes. -/
theorem reindexLinearEquiv_apply {m n : ℕ} (h : m = n) (a : H (R := R) K m) :
    reindexLinearEquiv K h a = reindex K h a := by
  subst n
  refine Quotient.inductionOn a ?_
  intro a
  rfl

namespace ComplexMap

variable {K} {L : OrderedComplex W}

/-- Simplicial pullback preserves actual quotient addition. -/
theorem pullback_add (f : ComplexMap K L) (n : ℕ) (a b : H (R := R) L n) :
    f.pullback n (a+b) = f.pullback n a + f.pullback n b := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply congrArg (Quotient.mk (cycleSetoid K n))
  rfl

/-- Simplicial pullback preserves the scalar action. -/
theorem pullback_smul (f : ComplexMap K L) (n : ℕ) (r : R) (a : H (R := R) L n) :
    f.pullback n (r • a) = r • f.pullback n a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply congrArg (Quotient.mk (cycleSetoid K n))
  rfl

/-- Pullback along the admitted simplicial maps, bundled as a linear map. -/
def pullbackLinear (f : ComplexMap K L) (n : ℕ) : H (R := R) L n →ₗ[R] H (R := R) K n where
  toFun := f.pullback n
  map_add' := f.pullback_add n
  map_smul' := f.pullback_smul n

end ComplexMap

end TopoAtlas.Cohomology.General
