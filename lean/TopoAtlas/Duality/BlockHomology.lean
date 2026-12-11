import TopoAtlas.Duality.FlagDuality
import TopoAtlas.Homology.InducedMaps

/-! Linear dual blocks as actual submodules of barycentric chains.
The differentials on these submodules restrict the flag boundary. -/
noncomputable section
namespace TopoAtlas.FlagDuality.Surface
open Finset
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq F]

abbrev OneArray (V E F : Type*) := (V → E → ZMod 2) × (V → F → ZMod 2) × (E → F → ZMod 2)
abbrev CenterArray (V E F : Type*) := (V → ZMod 2) × (E → ZMod 2) × (F → ZMod 2)
def packOne (x : OneFlags V E F) : OneArray V E F := (x.ve,x.vf,x.ef)
def packCenter (x : Centers V E F) : CenterArray V E F := (x.vertex,x.edge,x.face)
def unpackOne (x : OneArray V E F) : OneFlags V E F := ⟨x.1,x.2.1,x.2.2⟩

/-- Additive maps of these F₂ spaces are linear, by checking the two actual scalars. -/
def linearF2 {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod 2) A] [Module (ZMod 2) B] (f : A → B) (hf : ∀ a b, f (a+b) = f a + f b) :
    A →ₗ[ZMod 2] B where
  toFun := f
  map_add' := hf
  map_smul' r x := by
    have h : r = 0 ∨ r = 1 := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r
    rcases h with rfl | rfl
    · simpa using (AddMonoidHom.mk' f hf).map_zero
    · simp

variable (S : Surface V E F)

def d2Block : (V → ZMod 2) →ₗ[ZMod 2] (V → E → F → ZMod 2) :=
  linearF2 S.dualTwo (by intro a b; funext v e f; by_cases h : v ∈ S.ends e ∧ e ∈ S.sides f <;> simp [dualTwo,h])

def d1Block : (E → ZMod 2) →ₗ[ZMod 2] OneArray V E F :=
  linearF2 (fun a => packOne (S.dualOne a)) (by
    intro a b
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext e f
        by_cases h : e ∈ S.sides f <;> simp [packOne,dualOne,h])

def d0Block : (F → ZMod 2) →ₗ[ZMod 2] CenterArray V E F :=
  linearF2 (fun a => packCenter (dualZero a)) (by intro a b; rfl)

def flagBoundary2 : (V → E → F → ZMod 2) →ₗ[ZMod 2] OneArray V E F :=
  linearF2 (fun t => packOne (boundaryTwo t)) (by
    intro a b
    ext <;> simp [packOne,boundaryTwo,Finset.sum_add_distrib])

def flagBoundary1 : OneArray V E F →ₗ[ZMod 2] CenterArray V E F :=
  linearF2 (fun x => packCenter (boundaryOne (unpackOne x))) (by
    intro a b
    ext <;> simp [packCenter,unpackOne,boundaryOne,Finset.sum_add_distrib] <;> abel)

def cob0 : (V → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
  linearF2 S.deltaVertex (by intro a b; funext e; simp [deltaVertex,Finset.sum_add_distrib])

def cob1 : (E → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2) :=
  linearF2 S.deltaEdge (by intro a b; funext f; simp [deltaEdge,Finset.sum_add_distrib])

theorem flag2_block (a : V → ZMod 2) : flagBoundary2 (S.d2Block a) = S.d1Block (S.cob0 a) :=
  congrArg packOne (S.boundary_dualTwo a)

theorem flag1_block (b : E → ZMod 2) :
    flagBoundary1 (S.d1Block b) = d0Block (V := V) (E := E) (S.cob1 b) :=
  congrArg packCenter (S.boundary_dualOne b)

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem flags_square (t : V → E → F → ZMod 2) :
    flagBoundary1 (flagBoundary2 t) = 0 := congrArg packCenter (boundary_squared t)

/-- Linear isomorphisms onto actual spans of the barycentric blocks. -/
def verticesEquiv := LinearEquiv.ofInjective S.d2Block S.dualTwo_injective

def edgesEquiv := LinearEquiv.ofInjective S.d1Block (by
  intro a b h
  apply S.dualOne_injective
  exact congrArg unpackOne h)

def facesEquiv (V E F : Type*) := LinearEquiv.ofInjective (d0Block (V := V) (E := E) (F := F))
  (fun _ _ h => congrArg (fun z : CenterArray V E F => z.2.2) h)

abbrev Blocks2 := LinearMap.range S.d2Block
abbrev Blocks1 := LinearMap.range S.d1Block
abbrev Blocks0 (V E F : Type*) := LinearMap.range (d0Block (V := V) (E := E) (F := F))

/-- These are restrictions of the barycentric differential, not transposes supplied as data. -/
def restrict2 : S.Blocks2 →ₗ[ZMod 2] S.Blocks1 :=
  (flagBoundary2.comp S.Blocks2.subtype).codRestrict _ (by
    rintro ⟨t,a,rfl⟩
    exact ⟨S.cob0 a,(S.flag2_block a).symm⟩)

def restrict1 : S.Blocks1 →ₗ[ZMod 2] Blocks0 V E F :=
  (flagBoundary1.comp S.Blocks1.subtype).codRestrict _ (by
    rintro ⟨t,b,rfl⟩
    exact ⟨S.cob1 b,(S.flag1_block b).symm⟩)

def blockComplex : ThreeTerm (ZMod 2) S.Blocks2 S.Blocks1 (Blocks0 V E F) where
  d₂ := S.restrict2
  d₁ := S.restrict1
  square_zero := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    exact flags_square t.val

def cochainComplex : ThreeTerm (ZMod 2) (V → ZMod 2) (E → ZMod 2) (F → ZMod 2) where
  d₂ := S.cob0
  d₁ := S.cob1
  square_zero := by
    apply LinearMap.ext
    intro a
    have h := flags_square (S.d2Block a)
    rw [S.flag2_block, S.flag1_block] at h
    exact congrArg (fun z : CenterArray V E F => z.2.2) h

/-- The geometry-derived chain comparison in all three degrees. -/
def blockMap : ThreeTerm.ChainMap S.cochainComplex S.blockComplex where
  f₂ := S.verticesEquiv.toLinearMap
  f₁ := S.edgesEquiv.toLinearMap
  f₀ := (facesEquiv V E F).toLinearMap
  comm₂ := by apply LinearMap.ext; intro a; exact Subtype.ext (S.flag2_block a).symm
  comm₁ := by apply LinearMap.ext; intro b; exact Subtype.ext (S.flag1_block b).symm

def inverseBlockMap : ThreeTerm.ChainMap S.blockComplex S.cochainComplex where
  f₂ := S.verticesEquiv.symm.toLinearMap
  f₁ := S.edgesEquiv.symm.toLinearMap
  f₀ := (facesEquiv V E F).symm.toLinearMap
  comm₂ := by
    apply LinearMap.ext
    intro t
    apply S.edgesEquiv.injective
    change S.edgesEquiv (S.edgesEquiv.symm (S.restrict2 t)) = S.edgesEquiv (S.cob0 (S.verticesEquiv.symm t))
    rw [LinearEquiv.apply_symm_apply]
    have h := LinearMap.congr_fun S.blockMap.comm₂ (S.verticesEquiv.symm t)
    change S.edgesEquiv (S.cob0 _) = S.restrict2 (S.verticesEquiv (S.verticesEquiv.symm t)) at h
    simpa using h.symm
  comm₁ := by
    apply LinearMap.ext
    intro t
    apply (facesEquiv V E F).injective
    change facesEquiv V E F ((facesEquiv V E F).symm (S.restrict1 t)) = facesEquiv V E F (S.cob1 (S.edgesEquiv.symm t))
    rw [LinearEquiv.apply_symm_apply]
    have h := LinearMap.congr_fun S.blockMap.comm₁ (S.edgesEquiv.symm t)
    change facesEquiv V E F (S.cob1 _) = S.restrict1 (S.edgesEquiv (S.edgesEquiv.symm t)) at h
    simpa using h.symm

/-- Middle cohomology and dual-block homology are actual kernels modulo actual images. -/
def middleDuality : S.cochainComplex.Homology ≃ₗ[ZMod 2] S.blockComplex.Homology :=
  LinearEquiv.ofLinear S.blockMap.homologyMap S.inverseBlockMap.homologyMap
    (by
      apply LinearMap.ext
      intro q
      obtain ⟨z,rfl⟩ := S.blockComplex.classOf_surjective q
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [ThreeTerm.ChainMap.homologyMap_classOf, ThreeTerm.ChainMap.homologyMap_classOf]
      apply congrArg S.blockComplex.classOf
      apply Subtype.ext
      exact S.edgesEquiv.apply_symm_apply z.val)
    (by
      apply LinearMap.ext
      intro q
      obtain ⟨z,rfl⟩ := S.cochainComplex.classOf_surjective q
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [ThreeTerm.ChainMap.homologyMap_classOf, ThreeTerm.ChainMap.homologyMap_classOf]
      apply congrArg S.cochainComplex.classOf
      apply Subtype.ext
      exact S.edgesEquiv.symm_apply_apply z.val)

end TopoAtlas.FlagDuality.Surface
