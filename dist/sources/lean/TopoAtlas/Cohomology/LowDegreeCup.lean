import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Actual Alexander–Whitney cochains in degrees zero through three

The coboundaries and products below are the explicit alternating-face
formulas. `ThreeSkeleton` records actual admissible ordered edges, triangles
and tetrahedra, with every required face inclusion. Representatives are
identified only on admissible simplices. Consequently the construction also
works for a non-full complex: missing triangles are not silently filled.

The principal result constructs `H¹ × H¹ → H²` with integral signs over any
commutative ring. This is not yet the arbitrary-bidegree cup product.
-/

namespace TopoAtlas.Cohomology.LowDegree

variable {V R : Type*} [CommRing R]

/-- Raw vertex cochains. -/
abbrev C0 (V R : Type*) := V → R
/-- Raw edge cochains; values on absent edges are ignored by the quotient. -/
abbrev C1 (V R : Type*) := V → V → R
/-- Raw triangle cochains. -/
abbrev C2 (V R : Type*) := V → V → V → R
/-- Raw tetrahedron cochains. -/
abbrev C3 (V R : Type*) := V → V → V → V → R

/-- The alternating vertex-to-edge coboundary. -/
def delta0 (f : C0 V R) : C1 V R := fun i j => f j - f i
/-- The alternating edge-to-triangle coboundary. -/
def delta1 (a : C1 V R) : C2 V R := fun i j k => a j k - a i k + a i j
/-- The alternating triangle-to-tetrahedron coboundary. -/
def delta2 (b : C2 V R) : C3 V R :=
  fun i j k l => b j k l - b i k l + b i j l - b i j k

/-- The first coboundary squares to zero. -/
theorem delta1_delta0 (f : C0 V R) : delta1 (delta0 f) = 0 := by
  funext i j k
  simp only [delta1, delta0, Pi.zero_apply]
  ring

/-- The second coboundary also squares to zero. -/
theorem delta2_delta1 (a : C1 V R) : delta2 (delta1 a) = 0 := by
  funext i j k l
  simp only [delta2, delta1, Pi.zero_apply]
  ring

/-- The Alexander–Whitney product in bidegree `(0,1)`. -/
def cup01 (f : C0 V R) (a : C1 V R) : C1 V R := fun i j => f i * a i j
/-- The Alexander–Whitney product in bidegree `(1,0)`. -/
def cup10 (a : C1 V R) (f : C0 V R) : C1 V R := fun i j => a i j * f j
/-- The Alexander–Whitney product in bidegree `(1,1)`. -/
def cup11 (a b : C1 V R) : C2 V R := fun i j k => a i j * b j k
/-- The Alexander–Whitney product in bidegree `(0,2)`. -/
def cup02 (f : C0 V R) (b : C2 V R) : C2 V R := fun i j k => f i * b i j k
/-- The Alexander–Whitney product in bidegree `(2,0)`. -/
def cup20 (b : C2 V R) (f : C0 V R) : C2 V R := fun i j k => b i j k * f k
/-- The Alexander–Whitney product in bidegree `(1,2)`. -/
def cup12 (a : C1 V R) (b : C2 V R) : C3 V R := fun i j k l => a i j * b j k l
/-- The Alexander–Whitney product in bidegree `(2,1)`. -/
def cup21 (b : C2 V R) (a : C1 V R) : C3 V R := fun i j k l => b i j k * a k l

/-- The signed Leibniz identity for a vertex cochain times an edge cochain. -/
theorem leibniz01 (f : C0 V R) (a : C1 V R) :
    delta1 (cup01 f a) = cup11 (delta0 f) a + cup02 f (delta1 a) := by
  funext i j k
  simp only [delta1, delta0, cup01, cup11, cup02, Pi.add_apply]
  ring

/-- The minus sign is essential for an edge cochain times a vertex cochain. -/
theorem leibniz10 (a : C1 V R) (f : C0 V R) :
    delta1 (cup10 a f) = cup20 (delta1 a) f - cup11 a (delta0 f) := by
  funext i j k
  simp only [delta1, delta0, cup10, cup20, cup11, Pi.sub_apply]
  ring

/-- **Core chain-level identity:** signed Leibniz in bidegree `(1,1)`. -/
theorem leibniz11 (a b : C1 V R) :
    delta2 (cup11 a b) = cup21 (delta1 a) b - cup12 a (delta1 b) := by
  funext i j k l
  simp only [delta2, delta1, cup11, cup21, cup12, Pi.sub_apply]
  ring

/-- Associativity on three edge cochains, at the cochain level. -/
theorem cup111_associative (a b c : C1 V R) :
    cup21 (cup11 a b) c = cup12 a (cup11 b c) := by
  funext i j k l
  simp only [cup21, cup11, cup12]
  exact mul_assoc _ _ _

/-- Ordered simplex data through dimension three, with full face closure. -/
structure ThreeSkeleton (V : Type*) [LinearOrder V] where
  edge : V → V → Prop
  triangle : V → V → V → Prop
  tetrahedron : V → V → V → V → Prop
  edge_increasing : ∀ {i j}, edge i j → i < j
  triangle01 : ∀ {i j k}, triangle i j k → edge i j
  triangle02 : ∀ {i j k}, triangle i j k → edge i k
  triangle12 : ∀ {i j k}, triangle i j k → edge j k
  tetra012 : ∀ {i j k l}, tetrahedron i j k l → triangle i j k
  tetra013 : ∀ {i j k l}, tetrahedron i j k l → triangle i j l
  tetra023 : ∀ {i j k l}, tetrahedron i j k l → triangle i k l
  tetra123 : ∀ {i j k l}, tetrahedron i j k l → triangle j k l

variable [LinearOrder V] (K : ThreeSkeleton V)

/-- One-cocycles: the coboundary vanishes on the actual triangles only. -/
def Cycle1 := {a : C1 V R // ∀ i j k, K.triangle i j k → delta1 a i j k = 0}
/-- Two-cocycles: the coboundary vanishes on the actual tetrahedra only. -/
def Cycle2 := {b : C2 V R // ∀ i j k l, K.tetrahedron i j k l → delta2 b i j k l = 0}

/-- The cup product of one-cocycles is a two-cocycle. -/
def cupCycle (a b : Cycle1 (R := R) K) : Cycle2 (R := R) K :=
  ⟨cup11 a.val b.val, by
    intro i j k l h
    have hx := congrFun (congrFun (congrFun (congrFun (leibniz11 a.val b.val) i) j) k) l
    change delta2 (cup11 a.val b.val) i j k l =
      delta1 a.val i j k * b.val k l - a.val i j * delta1 b.val j k l at hx
    rw [hx, a.property i j k (K.tetra012 h), b.property j k l (K.tetra123 h)]
    simp⟩

/-- Degree-one cohomology relation; non-simplices do not affect it. -/
def Related1 (a b : Cycle1 (R := R) K) : Prop :=
  ∃ f : C0 V R, ∀ i j, K.edge i j → a.val i j - b.val i j = delta0 f i j

/-- Degree-two cohomology relation; boundaries are actual edge coboundaries. -/
def Related2 (a b : Cycle2 (R := R) K) : Prop :=
  ∃ f : C1 V R, ∀ i j k, K.triangle i j k → a.val i j k - b.val i j k = delta1 f i j k

/-- Reflexivity of degree-one cohomology. -/
theorem related1_refl (a : Cycle1 (R := R) K) : Related1 K a a := by
  refine ⟨0, ?_⟩
  intro i j _
  simp [delta0]

/-- Symmetry of degree-one cohomology. -/
theorem related1_symm {a b : Cycle1 (R := R) K} (h : Related1 K a b) : Related1 K b a := by
  obtain ⟨f, hf⟩ := h
  refine ⟨-f, ?_⟩
  intro i j he
  have h := hf i j he
  calc
    b.val i j - a.val i j = -(a.val i j - b.val i j) := by ring
    _ = -delta0 f i j := by rw [h]
    _ = delta0 (-f) i j := by simp [delta0]; ring

/-- Transitivity of degree-one cohomology. -/
theorem related1_trans {a b c : Cycle1 (R := R) K}
    (h : Related1 K a b) (h' : Related1 K b c) : Related1 K a c := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨f + g, ?_⟩
  intro i j he
  calc
    a.val i j - c.val i j = (a.val i j - b.val i j) + (b.val i j - c.val i j) := by ring
    _ = delta0 f i j + delta0 g i j := by rw [hf i j he, hg i j he]
    _ = delta0 (f + g) i j := by simp [delta0]; ring

/-- Reflexivity of degree-two cohomology. -/
theorem related2_refl (a : Cycle2 (R := R) K) : Related2 K a a := by
  refine ⟨0, ?_⟩
  intro i j k _
  simp [delta1]

/-- Symmetry of degree-two cohomology. -/
theorem related2_symm {a b : Cycle2 (R := R) K} (h : Related2 K a b) : Related2 K b a := by
  obtain ⟨f, hf⟩ := h
  refine ⟨-f, ?_⟩
  intro i j k he
  calc
    b.val i j k - a.val i j k = -(a.val i j k - b.val i j k) := by ring
    _ = -delta1 f i j k := by rw [hf i j k he]
    _ = delta1 (-f) i j k := by simp [delta1]; ring

/-- Transitivity of degree-two cohomology. -/
theorem related2_trans {a b c : Cycle2 (R := R) K}
    (h : Related2 K a b) (h' : Related2 K b c) : Related2 K a c := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨f + g, ?_⟩
  intro i j k he
  calc
    a.val i j k - c.val i j k = (a.val i j k - b.val i j k) + (b.val i j k - c.val i j k) := by ring
    _ = delta1 f i j k + delta1 g i j k := by rw [hf i j k he, hg i j k he]
    _ = delta1 (f + g) i j k := by simp [delta1]; ring

/-- Degree-one cycles modulo actual degree-one coboundaries. -/
def setoid1 : Setoid (Cycle1 (R := R) K) where
  r := Related1 K
  iseqv := ⟨related1_refl K, related1_symm K, related1_trans K⟩
/-- Degree-two cycles modulo actual degree-two coboundaries. -/
def setoid2 : Setoid (Cycle2 (R := R) K) where
  r := Related2 K
  iseqv := ⟨related2_refl K, related2_symm K, related2_trans K⟩
/-- First cohomology, currently as a quotient type (additive structure is future API). -/
abbrev H1 := Quotient (setoid1 (R := R) K)
/-- Second cohomology, currently as a quotient type. -/
abbrev H2 := Quotient (setoid2 (R := R) K)

/-- **Core theorem:** the `(1,1)` cup product is independent of both cycle representatives.
The bounding cochain is exhibited explicitly: `f ∪ b − a' ∪ g`. -/
theorem cup_respects_cohomology {a a' b b' : Cycle1 (R := R) K}
    (ha : Related1 K a a') (hb : Related1 K b b') :
    Related2 K (cupCycle K a b) (cupCycle K a' b') := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine ⟨cup01 f b.val - cup10 a'.val g, ?_⟩
  intro i j k htri
  have haij := hf i j (K.triangle01 htri)
  have hbjk := hg j k (K.triangle12 htri)
  have hac := a'.property i j k htri
  have hbc := b.property i j k htri
  dsimp [delta0] at haij hbjk
  dsimp [delta1] at hac hbc
  change a.val i j * b.val j k - a'.val i j * b'.val j k = _
  simp only [delta1, cup01, cup10, Pi.sub_apply]
  calc
    a.val i j * b.val j k - a'.val i j * b'.val j k
      = (a.val i j - a'.val i j) * b.val j k +
        a'.val i j * (b.val j k - b'.val j k) := by ring
    _ = (f j - f i) * b.val j k + a'.val i j * (g k - g j) := by rw [haij, hbjk]
    _ = (f j * b.val j k - a'.val j k * g k) -
          (f i * b.val i k - a'.val i k * g k) +
          (f i * b.val i j - a'.val i j * g j) := by
      have hbik : b.val i k = b.val j k + b.val i j := by
        apply sub_eq_zero.mp
        calc
          b.val i k - (b.val j k + b.val i j) = -(b.val j k - b.val i k + b.val i j) := by ring
          _ = 0 := by rw [hbc, neg_zero]
      have haik : a'.val i k = a'.val j k + a'.val i j := by
        apply sub_eq_zero.mp
        calc
          a'.val i k - (a'.val j k + a'.val i j) = -(a'.val j k - a'.val i k + a'.val i j) := by ring
          _ = 0 := by rw [hac, neg_zero]
      rw [hbik, haik]
      ring

/-- The actual cup product on quotient cohomology classes in bidegree `(1,1)`. -/
def cupClass : H1 (R := R) K → H1 (R := R) K → H2 (R := R) K :=
  Quotient.map₂ (cupCycle K) (by
    intro a a' ha b b' hb
    exact cup_respects_cohomology K ha hb)

/-- Computing the quotient cup product on representative cycles. -/
theorem cupClass_representatives (a b : Cycle1 (R := R) K) :
    cupClass K (Quotient.mk _ a) (Quotient.mk _ b) = Quotient.mk _ (cupCycle K a b) := rfl

end TopoAtlas.Cohomology.LowDegree
