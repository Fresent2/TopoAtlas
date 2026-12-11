import TopoAtlas.Cohomology.GeneralModule
import TopoAtlas.Cohomology.GradedCommutativity
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.DirectSum.Module

/-! Assemble the existing Alexander–Whitney product on supported cohomology classes
into the ring of finite sums. No ordinary commutativity instance is imposed. -/
noncomputable section
namespace TopoAtlas.Cohomology.Total

open TopoAtlas.Cohomology.General
open scoped DirectSum
variable {V W : Type*} [LinearOrder V] [LinearOrder W] {R : Type*} [CommRing R]
variable (K : OrderedComplex V)

/-- Equality of tagged classes follows from the explicit degree transport used by cup. -/
theorem tagged_eq {p q : ℕ} (h : p = q) (a : H (R := R) K p) (b : H (R := R) K q)
    (hab : reindex K h a = b) :
    GradedMonoid.mk (A := fun n => H (R := R) K n) p a = GradedMonoid.mk q b := by
  subst q
  rw [← reindexLinearEquiv_apply] at hab
  change a = b at hab
  cases hab
  rfl

local instance cupMul : GradedMonoid.GMul (fun n => H (R := R) K n) :=
  ⟨fun {i j} a b => cupClass K i j a b⟩

local instance cupOne : GradedMonoid.GOne (fun n => H (R := R) K n) := ⟨unitClass K⟩

/-- The graded-ring data use the existing actual quotients, bilinear cup map and unit cycle. -/
def gradedCupRing : DirectSum.GRing (fun n => H (R := R) K n) where
  mul {i j} a b := cupClass K i j a b
  mul_zero {i j} a := (cupBilinear K i j a).map_zero
  zero_mul {i j} b := by
    have h := (cupBilinear (R := R) K i j).map_zero
    exact DFunLike.congr_fun h b
  mul_add {i j} a b c := cup_add_right K i j a b c
  add_mul {i j} a b c := cup_add_left K i j a b c
  one := unitClass K
  one_mul := by
    rintro ⟨i, a⟩
    exact tagged_eq K (Nat.zero_add i) _ _ (cup_unit_left K i a)
  mul_one := by
    rintro ⟨i, a⟩
    exact tagged_eq K (Nat.add_zero i) _ _ (cup_unit_right K i a)
  mul_assoc := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩
    exact tagged_eq K (Nat.add_assoc i j k) _ _ (cupClass_associative K i j k a b c)
  natCast n := n • unitClass K
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • unitClass K
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

instance totalGrades : DirectSum.GRing (fun n => H (R := R) K n) := gradedCupRing K

/-- Finite-support total cohomology, with the induced ordinary associative ring structure. -/
abbrev TotalH (R : Type*) [CommRing R] := ⨁ n : ℕ, H (R := R) K n

/-- Multiplication of pure terms recovers the actual Alexander–Whitney product. -/
theorem pure_mul (p q : ℕ) (a : H (R := R) K p) (b : H (R := R) K q) :
    DirectSum.of _ p a * DirectSum.of _ q b = DirectSum.of _ (p+q) (cupClass K p q a b) :=
  DirectSum.of_mul_of a b

/-- In the direct sum the two degrees p+q and q+p are canonically comparable.
The sign multiplies a coefficient of the homogeneous summand. -/
theorem pure_graded_comm (p q : ℕ) (a : H (R := R) K p) (b : H (R := R) K q) :
    DirectSum.of _ p a * DirectSum.of _ q b =
      DirectSum.of _ (q+p) (((-1 : R)^(p*q)) • cupClass K q p b a) := by
  rw [pure_mul, cupClass_graded_commutative]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  exact (tagged_eq K (Nat.add_comm q p) _ _ rfl).symm

variable {K} {L : OrderedComplex W}

/-- Pullback on the total ring for maps preserving each strictly ordered simplex. -/
def pullbackRing (f : ComplexMap K L) : TotalH L R →+* TotalH K R :=
  DirectSum.toSemiring
    (fun n => (DirectSum.of (fun m => H (R := R) K m) n).comp (f.pullbackLinear n).toAddMonoidHom)
    (by rfl)
    (by
      intro i j a b
      change DirectSum.of _ (i+j) (f.pullback _ (cupClass L i j a b)) = _
      rw [f.cup_naturality]
      exact (pure_mul K i j _ _).symm)

/-- The contravariant total-ring map restricts to the previously verified degreewise map. -/
theorem pullbackRing_pure (f : ComplexMap K L) (n : ℕ) (a : H (R := R) L n) :
    pullbackRing f (DirectSum.of _ n a) = DirectSum.of _ n (f.pullback n a) := by
  apply DirectSum.toSemiring_of

theorem pullbackRing_id : pullbackRing (R := R) (ComplexMap.id K) = RingHom.id (TotalH K R) := by
  apply DirectSum.ringHom_ext
  intro n a
  rw [pullbackRing_pure, ComplexMap.pullback_id, RingHom.id_apply]

theorem pullbackRing_comp {U : Type*} [LinearOrder U] {M : OrderedComplex U}
    (g : ComplexMap L M) (f : ComplexMap K L) :
    pullbackRing (R := R) (ComplexMap.comp g f) = (pullbackRing f).comp (pullbackRing g) := by
  apply DirectSum.ringHom_ext
  intro n a
  simp only [RingHom.comp_apply, pullbackRing_pure, ComplexMap.pullback_comp]

end TopoAtlas.Cohomology.Total
