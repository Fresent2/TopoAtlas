import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# An explicit bridge to mathlib's actual singular homology

This module specializes existing mathlib results, with provenance classified
as `mathlib-reuse`. The object is mathlib's singular homology functor applied
to an actual topological space and coefficient module, not the custom
three-term presentation elsewhere in TopoAtlas. Totally disconnected spaces
have no positive-degree singular homology; degree zero is a direct sum of
coefficient copies. Point and finite discrete examples are consequences.
The general singular homotopy-invariance bridge is not claimed here.
-/

noncomputable section

namespace TopoAtlas.SingularDiscrete

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology DirectSum

universe u
variable (R : Type u) [Ring R]

/-- Actual singular homology with coefficients in the rank-one R-module. -/
def singularModule (n : ℕ) (X : TopCat.{u}) : ModuleCat.{u} R :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X

/-- Mathlib's positive-degree vanishing theorem specialized to R-module coefficients. -/
theorem higher_isZero (X : TopCat.{u}) [TotallyDisconnectedSpace X]
    (n : ℕ) (hn : n ≠ 0) : IsZero (singularModule R n X) :=
  isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{u} R) n (ModuleCat.of R R) X hn

/-- Actual H₀ of a totally disconnected space is the direct sum indexed by its points. -/
def zeroIsoDirectSum (X : TopCat.{u}) [TotallyDisconnectedSpace X] :
    singularModule R 0 X ≅ ModuleCat.of R (DirectSum X (fun _ => R)) := by
  classical
  exact singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{u} R) (ModuleCat.of R R) X ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : X => ModuleCat.of R R)

/-- A set equipped with the discrete topology, as an actual object of TopCat. -/
def discreteSpace (ι : Type u) : TopCat.{u} := @TopCat.of ι ⊥

instance (ι : Type u) : DiscreteTopology (discreteSpace ι) := ⟨rfl⟩

/-- Positive singular homology of an arbitrary discrete space vanishes. -/
theorem discrete_higher_isZero (ι : Type u) (n : ℕ) (hn : n ≠ 0) :
    IsZero (singularModule R n (discreteSpace ι)) := higher_isZero R _ n hn

/-- For a finite discrete space, actual H₀ is the finite coordinate module. -/
def finiteDiscreteH0Equiv (ι : Type u) [Fintype ι] :
    singularModule R 0 (discreteSpace ι) ≃ₗ[R] (ι → R) := by
  classical
  exact (zeroIsoDirectSum R (discreteSpace ι)).toLinearEquiv.trans
    (DirectSum.linearEquivFunOnFintype R ι (fun _ => R))

/-- The degree-zero singular homology of a point is isomorphic to its coefficient module. -/
def pointH0Iso : singularModule R 0 (discreteSpace PUnit.{u+1}) ≅ ModuleCat.of R R :=
  singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{u} R) (ModuleCat.of R R) (discreteSpace PUnit.{u+1}) ≪≫
    coproductUniqueIso (fun _ : PUnit.{u+1} => ModuleCat.of R R)

/-- Every positive-degree singular homology class of a point is zero. -/
theorem point_higher_class_eq_zero (n : ℕ) (hn : n ≠ 0)
    (a : singularModule R n (discreteSpace PUnit.{u+1})) : a = 0 := by
  haveI : Subsingleton (singularModule R n (discreteSpace PUnit.{u+1})) :=
    ModuleCat.isZero_iff_subsingleton.mp (discrete_higher_isZero R _ n hn)
  exact Subsingleton.elim a 0

/-- The H₀ class corresponding to a coefficient under the explicit point isomorphism. -/
def pointClass (r : R) : singularModule R 0 (discreteSpace PUnit.{u+1}) :=
  (pointH0Iso R).toLinearEquiv.symm r

/-- For nonzero coefficients, the point has a nonzero H₀ generator. -/
theorem point_generator_nonzero [Nontrivial R] : pointClass R 1 ≠ 0 := by
  intro h
  have he := congrArg (pointH0Iso R).toLinearEquiv h
  simp only [pointClass, LinearEquiv.apply_symm_apply, map_zero] at he
  exact one_ne_zero he

end TopoAtlas.SingularDiscrete
