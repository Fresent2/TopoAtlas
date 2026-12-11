import TopoAtlas.Cohomology.TorusLinear
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The actual finite cup pairing is a perfect linear duality

This upgrades the previously proved nondegeneracy to an explicit isomorphism
from the actual first cohomology module to its linear dual. Surjectivity is
proved by constructing a class for an arbitrary linear functional, not by
assuming a perfect pairing or merely comparing preselected coordinate spaces.
-/

namespace TopoAtlas.Cohomology.TorusBridge

open General

local notation "F₂" => ZMod 2
local notation "H¹" => H (R := F₂) orderedComplex 1

/-- The first coordinate class, represented by the already verified finite cocycle basis. -/
def firstGenerator : H¹ := generalH1LinearEquiv.symm (1,0)

/-- The second coordinate class. -/
def secondGenerator : H¹ := generalH1LinearEquiv.symm (0,1)

/-- Every actual degree-one class is the linear combination of its two period coordinates. -/
theorem coordinates_reconstruct (a : H¹) :
    a = (generalH1LinearEquiv a).1 • firstGenerator +
      (generalH1LinearEquiv a).2 • secondGenerator := by
  apply generalH1LinearEquiv.injective
  simp [firstGenerator, secondGenerator, Prod.smul_mk, smul_eq_mul]

/-- The bilinear pairing is actual general cup followed by the actual face-trace equivalence. -/
def generalCupPairing : H¹ →ₗ[F₂] Module.Dual F₂ H¹ :=
  (cupBilinear orderedComplex 1 1).compr₂ generalH2LinearEquiv.toLinearMap

/-- Its coordinate matrix is computed from the real finite cochain product. -/
theorem generalCupPairing_coordinates (a b : H¹) :
    generalCupPairing a b =
      (generalH1LinearEquiv a).1 * (generalH1LinearEquiv b).2 +
      (generalH1LinearEquiv a).2 * (generalH1LinearEquiv b).1 :=
  general_cup_coordinates a b

/-- Testing against the two actual basis classes proves injectivity of the duality map. -/
theorem generalCupPairing_injective : Function.Injective generalCupPairing := by
  intro a b h
  apply generalH1LinearEquiv.injective
  apply Prod.ext
  · have hh := congrArg (fun f : Module.Dual F₂ H¹ => f secondGenerator) h
    simpa [generalCupPairing_coordinates, secondGenerator] using hh
  · have hh := congrArg (fun f : Module.Dual F₂ H¹ => f firstGenerator) h
    simpa [generalCupPairing_coordinates, firstGenerator] using hh

/-- Every linear functional has an explicit cup-dual class, with swapped basis evaluations. -/
theorem generalCupPairing_surjective : Function.Surjective generalCupPairing := by
  intro f
  refine ⟨generalH1LinearEquiv.symm (f secondGenerator, f firstGenerator), ?_⟩
  ext b
  rw [generalCupPairing_coordinates]
  simp only [LinearEquiv.apply_symm_apply]
  calc
    f secondGenerator * (generalH1LinearEquiv b).2 +
        f firstGenerator * (generalH1LinearEquiv b).1 =
      (generalH1LinearEquiv b).1 • f firstGenerator +
        (generalH1LinearEquiv b).2 • f secondGenerator := by simp only [smul_eq_mul]; ring
    _ = f ((generalH1LinearEquiv b).1 • firstGenerator +
        (generalH1LinearEquiv b).2 • secondGenerator) := by rw [map_add, map_smul, map_smul]
    _ = f b := congrArg f (coordinates_reconstruct b).symm

/-- **Perfect finite cup duality:** H¹ of this actual complex is linearly isomorphic to its dual. -/
noncomputable def finiteCupDuality : H¹ ≃ₗ[F₂] Module.Dual F₂ H¹ :=
  LinearEquiv.ofBijective generalCupPairing
    ⟨generalCupPairing_injective, generalCupPairing_surjective⟩

/-- The resulting duality evaluates by the cup product and total face trace, not an imposed form. -/
theorem finiteCupDuality_apply (a b : H¹) :
    finiteCupDuality a b = generalH2LinearEquiv (cupClass orderedComplex 1 1 a b) := rfl

end TopoAtlas.Cohomology.TorusBridge
