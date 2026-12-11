import TopoAtlas.Homology.SingularPrism
import TopoAtlas.Compat.PrismCancellation
import Mathlib.Topology.Homotopy.Contractible

/-! The spatial leg of prism simplex i repeats vertex i. Its time leg is the affine
extension sending vertices 0,…,i to 0 and all remaining vertices to 1. -/
noncomputable section
namespace TopoAtlas.PrismGeometry
open CategoryTheory SimplexCategory Opposite Simplicial TopoAtlas.SingularPrism
universe w
variable {X Y : TopCat.{w}} {f g : X ⟶ Y}

def cut {n : ℕ} (i : Fin (n+1)) : ⦋n+1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun j => if j.val ≤ i.val then 0 else 1, by
    intro a b hab
    change (if a.val ≤ i.val then (0 : Fin 2) else 1) ≤ (if b.val ≤ i.val then 0 else 1)
    have h : a.val ≤ b.val := hab
    split_ifs <;> omega⟩

private theorem dropIndex {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) :
    ((SimplexCategory.δ i).toOrderHom k).val =
      if k.val < i.val then k.val else k.val+1 := by
  change (i.succAbove k).val = _
  unfold Fin.succAbove
  split_ifs <;> simp_all [Fin.lt_def]

private theorem repeatIndex {n : ℕ} (i : Fin (n+1)) (k : Fin (n+2)) :
    ((SimplexCategory.σ i).toOrderHom k).val =
      if i.val < k.val then k.val-1 else k.val := by
  change (i.predAbove k).val = _
  unfold Fin.predAbove
  by_cases h : i.val < k.val
  · have h' : i.castSucc < k := h
    simp only [h,h',dite_true,if_true,Fin.val_pred]
  · have h' : ¬i.castSucc < k := h
    simp only [h,h',dite_false,if_false]
    rfl

private theorem cutValue {n : ℕ} (i : Fin (n+1)) (k : Fin (n+2)) :
    (cut i).toOrderHom k = if k.val ≤ i.val then 0 else 1 := rfl

local macro "cut_arith" : tactic => `(tactic|
  (ext k
   simp only [SimplexCategory.comp_toOrderHom,OrderHom.comp_coe,Function.comp_apply,cutValue,dropIndex,
     repeatIndex, Fin.val_castSucc,Fin.val_succ,Fin.val_last,Fin.val_zero, SimplexCategory.const,
     SimplexCategory.Hom.toOrderHom_mk,OrderHom.coe_mk]
   split_ifs <;> first | rfl | omega))

theorem topCut (n : ℕ) : SimplexCategory.δ 0 ≫ cut (0 : Fin (n+1)) =
    SimplexCategory.const ⦋n⦌ ⦋1⦌ 1 := by cut_arith

theorem bottomCut (n : ℕ) : SimplexCategory.δ (Fin.last (n+1)) ≫ cut (Fin.last n) =
    SimplexCategory.const ⦋n⦌ ⦋1⦌ 0 := by cut_arith

theorem earlyFace {n} (i : Fin (n+2)) (j : Fin (n+1)) (h : i ≤ j.castSucc) :
    SimplexCategory.δ i.castSucc ≫ cut j.succ = cut j := by
  have : i.val ≤ j.val := h
  cut_arith

theorem jointFace {n} (j : Fin (n+1)) :
    SimplexCategory.δ j.castSucc.succ ≫ cut j.succ =
    SimplexCategory.δ j.castSucc.succ ≫ cut j.castSucc := by cut_arith

theorem lateFace {n} (i : Fin (n+2)) (j : Fin (n+1)) (h : j.castSucc < i) :
    SimplexCategory.δ i.succ ≫ cut j.castSucc = cut j := by
  have : j.val < i.val := h
  cut_arith

theorem earlyDegeneracy {n} (i j : Fin (n+1)) (h : i ≤ j) :
    SimplexCategory.σ i.castSucc ≫ cut j = cut j.succ := by
  have : i.val ≤ j.val := h
  cut_arith

theorem lateDegeneracy {n} (i j : Fin (n+1)) (h : j ≤ i) :
    SimplexCategory.σ i.succ ≫ cut j = cut j.castSucc := by
  have : j.val ≤ i.val := h
  cut_arith

def geom {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : C(SimplexCategory.toTop.{w}.obj ⦋m⦌, SimplexCategory.toTop.obj ⦋n⦌) :=
  (SimplexCategory.toTop.map θ).hom

theorem geom_comp {m n k : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋k⦌) (p) :
    geom.{w} (a ≫ b) p = geom b (geom a p) := by simp only [geom,Functor.map_comp]; rfl

def restrict {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : Simplex X n) : Simplex X m :=
  (TopCat.toSSet.obj X).map θ.op σ

def time (p : SimplexCategory.toTop.{w}.obj ⦋1⦌) : unitInterval := stdSimplexHomeomorphUnitInterval p.down

def tile (H : ContinuousMap.Homotopy f.hom g.hom) {m n : ℕ}
    (t : ⦋m⦌ ⟶ ⦋1⦌) (s : ⦋m⦌ ⟶ ⦋n⦌) (σ : Simplex X n) : Simplex Y m :=
  ⟨TopCat.ofHom ⟨fun p => H (time (geom t p), actualMap σ (geom s p)),
    H.continuous.comp (((stdSimplexHomeomorphUnitInterval.continuous.comp Homeomorph.ulift.continuous).comp
      (geom t).continuous).prodMk ((actualMap σ).continuous.comp (geom s).continuous))⟩⟩

theorem simplex_ext {n} {a b : Simplex X n} (h : ∀ p, actualMap a p = actualMap b p) : a = b := by
  apply ULift.ext
  apply TopCat.hom_ext
  exact ContinuousMap.ext h

theorem restrict_tile (H : ContinuousMap.Homotopy f.hom g.hom) {k m n}
    (θ : ⦋k⦌ ⟶ ⦋m⦌) (t : ⦋m⦌ ⟶ ⦋1⦌) (s : ⦋m⦌ ⟶ ⦋n⦌) (σ : Simplex X n) :
    restrict θ (tile H t s σ) = tile H (θ ≫ t) (θ ≫ s) σ := by
  apply simplex_ext
  intro p
  change H (time (geom t (geom θ p)), actualMap σ (geom s (geom θ p))) =
    H (time (geom (θ ≫ t) p), actualMap σ (geom (θ ≫ s) p))
  simp only [geom_comp]

theorem tile_restrict (H : ContinuousMap.Homotopy f.hom g.hom) {k m n}
    (t : ⦋k⦌ ⟶ ⦋1⦌) (s : ⦋k⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : Simplex X n) :
    tile H t s (restrict θ σ) = tile H t (s ≫ θ) σ := by
  apply simplex_ext
  intro p
  change H (_, actualMap σ (geom θ (geom s p))) = H (_, actualMap σ (geom (s ≫ θ) p))
  rw [geom_comp]

private theorem constantTime {n} (b : Fin 2) (p : SimplexCategory.toTop.{w}.obj ⦋n⦌) :
    time (geom (SimplexCategory.const ⦋n⦌ ⦋1⦌ b) p) =
      stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (S := ℝ) b) := by
  let a := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  let c := SimplexCategory.const ⦋0⦌ ⦋1⦌ b
  have h : SimplexCategory.const ⦋n⦌ ⦋1⦌ b = a ≫ c := by ext; rfl
  rw [h,geom_comp,Subsingleton.elim (geom a p) vertex0]
  change stdSimplexHomeomorphUnitInterval (stdSimplex.map c.toOrderHom (stdSimplex.vertex (S := ℝ) (0 : Fin 1))) = _
  rw [stdSimplex.map_vertex]
  rfl

private theorem geom_id {n} (p : SimplexCategory.toTop.{w}.obj ⦋n⦌) : geom (𝟙 ⦋n⦌) p = p := by
  unfold geom
  rw [SimplexCategory.toTop.map_id]
  rfl

theorem tile_top (H : ContinuousMap.Homotopy f.hom g.hom) {n} (σ : Simplex X n) :
    tile H (SimplexCategory.const _ _ 1) (𝟙 _) σ = (TopCat.toSSet.map g).app _ σ := by
  apply simplex_ext
  intro p
  change H (time (geom _ p), actualMap σ (geom (𝟙 _) p)) = g.hom (actualMap σ p)
  rw [constantTime]
  rw [geom_id]
  exact H.apply_one _

theorem tile_bottom (H : ContinuousMap.Homotopy f.hom g.hom) {n} (σ : Simplex X n) :
    tile H (SimplexCategory.const _ _ 0) (𝟙 _) σ = (TopCat.toSSet.map f).app _ σ := by
  apply simplex_ext
  intro p
  change H (time (geom _ p), actualMap σ (geom (𝟙 _) p)) = f.hom (actualMap σ p)
  rw [constantTime]
  rw [geom_id]
  exact H.apply_zero _

/-- Faces and degeneracies of all geometric prism pieces. -/
def simplicialPrism (H : ContinuousMap.Homotopy f.hom g.hom) :
    SimplicialObject.Homotopy (TopCat.toSSet.map f) (TopCat.toSSet.map g) where
  h i := fun σ => tile H (cut i) (SimplexCategory.σ i) σ
  h_zero_comp_δ_zero n := by
    ext σ : 1
    change restrict _ (tile H _ _ σ) = _
    rw [restrict_tile,topCut,SimplexCategory.δ_comp_σ_self' (show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc by rfl)]
    exact tile_top H σ
  h_last_comp_δ_last n := by
    ext σ : 1
    change restrict _ (tile H _ _ σ) = _
    rw [restrict_tile,bottomCut,SimplexCategory.δ_comp_σ_succ' (show Fin.last (n+1) = (Fin.last n).succ by rfl)]
    exact tile_bottom H σ
  h_succ_comp_δ_castSucc_of_lt i j h := by
    ext σ : 1
    change restrict _ (tile H _ _ σ) = tile H _ _ (restrict _ σ)
    rw [restrict_tile,tile_restrict,earlyFace i j h, SimplexCategory.δ_comp_σ_of_le h]
  h_succ_comp_δ_castSucc_succ j := by
    ext σ : 1
    change restrict _ (tile H _ _ σ) = restrict _ (tile H _ _ σ)
    rw [restrict_tile,restrict_tile,jointFace, SimplexCategory.δ_comp_σ_succ,SimplexCategory.δ_comp_σ_self' (by rfl)]
  h_castSucc_comp_δ_succ_of_lt i j h := by
    ext σ : 1
    change restrict _ (tile H _ _ σ) = tile H _ _ (restrict _ σ)
    rw [restrict_tile,tile_restrict,lateFace i j h,SimplexCategory.δ_comp_σ_of_gt h]
  h_comp_σ_castSucc_of_le i j h := by
    ext σ : 1
    change restrict _ (tile H _ _ σ) = tile H _ _ (restrict _ σ)
    rw [restrict_tile,tile_restrict,earlyDegeneracy i j h, SimplexCategory.σ_comp_σ h]
  h_comp_σ_succ_of_lt i j h := by
    ext σ : 1
    change restrict _ (tile H _ _ σ) = tile H _ _ (restrict _ σ)
    rw [restrict_tile,tile_restrict,lateDegeneracy i j h, SimplexCategory.σ_comp_σ h]

open AlgebraicTopology CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (A : C)

/-- The signed prism sum gives a homotopy of the actual pinned singular chain maps. -/
def chainHomotopy (H : ContinuousMap.Homotopy f.hom g.hom) :
    _root_.Homotopy (((singularChainComplexFunctor C).obj A).map f)
      (((singularChainComplexFunctor C).obj A).map g) :=
  ((simplicialPrism H).whiskerRight (sigmaConst.obj A)).toChainHomotopy

/-- Geometric homotopy invariance in all degrees for arbitrary topological spaces. -/
theorem singular_homotopy_invariance [CategoryWithHomology C] (n : ℕ)
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    ((singularHomologyFunctor C n).obj A).map f = ((singularHomologyFunctor C n).obj A).map g :=
  (chainHomotopy A H).homologyMap_eq n

/-- The inverse map on homology is induced by the actual inverse up to homotopy. -/
def homotopyEquivIso [CategoryWithHomology C] (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    ((singularHomologyFunctor C n).obj A).obj X ≅ ((singularHomologyFunctor C n).obj A).obj Y where
  hom := ((singularHomologyFunctor C n).obj A).map (TopCat.ofHom e.toFun)
  inv := ((singularHomologyFunctor C n).obj A).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp, ← ((singularHomologyFunctor C n).obj A).map_id X]
    exact singular_homotopy_invariance A n e.left_inv.some
  inv_hom_id := by
    rw [← Functor.map_comp, ← ((singularHomologyFunctor C n).obj A).map_id Y]
    exact singular_homotopy_invariance A n e.right_inv.some

/-- Contractible spaces have zero positive singular homology, by comparison to a point. -/
theorem contractible_higher [CategoryWithHomology C] (X : TopCat.{w}) [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) : IsZero (((singularHomologyFunctor C n).obj A).obj X) := by
  let P : TopCat.{w} := TopCat.of (ULift.{w} Unit)
  let e : ContinuousMap.HomotopyEquiv X P := (ContractibleSpace.hequiv (X := X) (Y := ULift.{w} Unit)).some
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n A P hn).of_iso (homotopyEquivIso A n e)

end TopoAtlas.PrismGeometry
