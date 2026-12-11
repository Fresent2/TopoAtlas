import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic

/-! Degree zero of the geometric singular prism inside the pinned mathlib functor. -/
noncomputable section
namespace TopoAtlas.SingularPrism

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite Simplicial
open CategoryTheory.Preadditive
universe u v w

abbrev Simplex (X : TopCat.{w}) (n : ℕ) := (TopCat.toSSet.obj X).obj (op ⦋n⦌)

variable {X Y : TopCat.{w}} {f g : X ⟶ Y}

/-- Express a singular simplex as the continuous map in the restricted Yoneda definition. -/
def actualMap {n : ℕ} (σ : Simplex X n) : C(SimplexCategory.toTop.obj ⦋n⦌, X) :=
  TopCat.Hom.hom (Y := X) (X := SimplexCategory.toTop.obj ⦋n⦌) σ.down

/-- The unique parameter point of a singular zero-simplex. -/
def vertex0 : SimplexCategory.toTop.{w}.obj ⦋0⦌ := ⟨stdSimplex.vertex (S := ℝ) (0 : Fin 1)⟩

/-- The track of the actual point represented by σ, as an actual singular 1-simplex. -/
def prism (H : ContinuousMap.Homotopy f.hom g.hom) (σ : Simplex X 0) : Simplex Y 1 :=
  ⟨TopCat.ofHom ⟨fun p => H (stdSimplexHomeomorphUnitInterval p.down, actualMap σ vertex0),
    H.continuous.comp ((stdSimplexHomeomorphUnitInterval.continuous.comp
      Homeomorph.ulift.continuous).prodMk continuous_const)⟩⟩

theorem first_face (H : ContinuousMap.Homotopy f.hom g.hom) (σ : Simplex X 0) :
    (TopCat.toSSet.obj Y).δ (0 : Fin 2) (prism H σ) = (TopCat.toSSet.map g).app _ σ := by
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro p
  have he : p = vertex0 := @Subsingleton.elim (SimplexCategory.toTop.obj ⦋0⦌) inferInstance p vertex0
  subst p
  change H (stdSimplexHomeomorphUnitInterval
    (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))), _) = _
  rw [stdSimplex.map_vertex]
  change H (1, _) = _
  exact H.apply_one _

theorem last_face (H : ContinuousMap.Homotopy f.hom g.hom) (σ : Simplex X 0) :
    (TopCat.toSSet.obj Y).δ (1 : Fin 2) (prism H σ) = (TopCat.toSSet.map f).app _ σ := by
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro p
  have he : p = vertex0 := @Subsingleton.elim (SimplexCategory.toTop.obj ⦋0⦌) inferInstance p vertex0
  subst p
  change H (stdSimplexHomeomorphUnitInterval
    (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) (stdSimplex.vertex (S := ℝ) (0 : Fin 1))), _) = _
  rw [stdSimplex.map_vertex]
  change H (0, _) = _
  exact H.apply_zero _

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (A : C)

abbrev chains := (singularChainComplexFunctor.{w} C).obj A

/-- Coproduct inclusion of a genuine singular simplex with coefficient object A. -/
def generator (n : ℕ) (σ : Simplex X n) : A ⟶ ((chains A).obj X).X n :=
  Sigma.ι (fun _ : Simplex X n => A) σ

theorem generator_map (n : ℕ) (σ : Simplex X n) (f : X ⟶ Y) :
    generator A n σ ≫ ((chains A).map f).f n =
      generator A n ((TopCat.toSSet.map f).app _ σ) := by
  change Sigma.ι _ _ ≫ Sigma.map' _ _ = _
  rw [Sigma.ι_comp_map', Category.id_comp]
  rfl

/-- In the pinned singular complex the boundary is the alternating sum of the two endpoints. -/
theorem generator_boundary (τ : Simplex Y 1) :
    generator A 1 τ ≫ ((chains A).obj Y).d 1 0 =
    generator A 0 ((TopCat.toSSet.obj Y).δ 0 τ) - generator A 0 ((TopCat.toSSet.obj Y).δ 1 τ) := by
  let S : SimplicialObject C := (TopCat.toSSet.obj Y) ⋙ (sigmaConst.obj A)
  change Sigma.ι _ τ ≫ ((alternatingFaceMapComplex C).obj S).d (0+1) 0 = _
  rw [alternatingFaceMapComplex_obj_d]
  have h (i : Fin 2) : Sigma.ι (fun _ : Simplex Y 1 => A) τ ≫ S.δ i =
      generator A 0 ((TopCat.toSSet.obj Y).δ i τ) := by
    change Sigma.ι _ τ ≫ Sigma.map' (f := fun _ : Simplex Y 1 => A) (g := fun _ : Simplex Y 0 => A) (fun σ : Simplex Y 1 => (TopCat.toSSet.obj Y).δ i σ) (fun _ => 𝟙 A) = _
    rw [Sigma.ι_comp_map', Category.id_comp]
    rfl
  change Sigma.ι _ τ ≫ (∑ i : Fin 2, (-1 : ℤ)^i.val • S.δ i) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    ← sub_eq_add_neg, comp_sub, h]

/-- An explicit chain level factorization of the endpoint difference. -/
theorem boundary_prism (H : ContinuousMap.Homotopy f.hom g.hom) (σ : Simplex X 0) :
    generator A 1 (prism H σ) ≫ ((chains A).obj Y).d 1 0 =
      generator A 0 σ ≫ ((chains A).map g).f 0 - generator A 0 σ ≫ ((chains A).map f).f 0 := by
  rw [generator_boundary, first_face, last_face, generator_map, generator_map]

/-- Homotopic continuous maps on arbitrary spaces induce exactly the same morphism
on mathlib's standard degree-zero singular homology with coefficients A. -/
theorem homotopy_eq_H0 [CategoryWithHomology C] (H : ContinuousMap.Homotopy f.hom g.hom) :
    ((singularHomologyFunctor C 0).obj A).map f = ((singularHomologyFunctor C 0).obj A).map g := by
  let K := (chains A).obj X
  let L := (chains A).obj Y
  change HomologicalComplex.homologyMap ((chains A).map f) 0 = HomologicalComplex.homologyMap ((chains A).map g) 0
  rw [← cancel_epi K.isoHomologyι₀.inv, ChainComplex.isoHomologyι₀_inv_naturality,
    ChainComplex.isoHomologyι₀_inv_naturality]
  congr 1
  rw [← cancel_epi (K.pOpcycles 0), HomologicalComplex.p_opcyclesMap, HomologicalComplex.p_opcyclesMap]
  apply Sigma.hom_ext
  intro σ
  have h := congrArg (fun t => t ≫ L.pOpcycles 0) (boundary_prism A H σ)
  simp only [L, Category.assoc, HomologicalComplex.d_pOpcycles, Limits.comp_zero, sub_comp] at h
  exact (sub_eq_zero.mp h.symm).symm

end TopoAtlas.SingularPrism
