import TopoAtlas.Cohomology.GeneralNaturality
import TopoAtlas.Cohomology.LowDegreeCup

/-!
# Exact comparison of the list and low-degree cochain presentations

For any actual ordered complex, its first three skeletons induce the previous
`LowDegree` API. The comparison maps in degrees one and two are inverse on
the actual quotient types and preserve the (1,1) cup. Thus the general AW
construction and the concrete low-degree development are connected by
proved maps, not only by matching terminology.
-/

namespace TopoAtlas.Cohomology.Comparison

open General

variable {V R : Type*} [LinearOrder V] [CommRing R] (K : OrderedComplex V)

/-- Restrict an ordered list complex to its actual three-skeleton. -/
def lowSkeleton : LowDegree.ThreeSkeleton V where
  edge i j := K.simplex [i,j]
  triangle i j k := K.simplex [i,j,k]
  tetrahedron i j k l := K.simplex [i,j,k,l]
  edge_increasing := by
    intro i j h
    simpa using K.ordered h
  triangle01 := by
    intro i j k h
    exact K.sublist_closed (List.eraseIdx_sublist [i,j,k] 2) h
  triangle02 := by
    intro i j k h
    exact K.sublist_closed (List.eraseIdx_sublist [i,j,k] 1) h
  triangle12 := by
    intro i j k h
    exact K.sublist_closed (List.eraseIdx_sublist [i,j,k] 0) h
  tetra012 := by
    intro i j k l h
    exact K.sublist_closed (List.eraseIdx_sublist [i,j,k,l] 3) h
  tetra013 := by
    intro i j k l h
    exact K.sublist_closed (List.eraseIdx_sublist [i,j,k,l] 2) h
  tetra023 := by
    intro i j k l h
    exact K.sublist_closed (List.eraseIdx_sublist [i,j,k,l] 1) h
  tetra123 := by
    intro i j k l h
    exact K.sublist_closed (List.eraseIdx_sublist [i,j,k,l] 0) h

omit [LinearOrder V] in
/-- The general differential on a two-vertex simplex is the old δ₀ formula. -/
theorem delta_pair (a : RawCochain V R) (i j : V) : delta a [i,j] = a [j] - a [i] := by
  simp only [delta, sub_zero]

omit [LinearOrder V] in
/-- The general differential on a three-vertex simplex is the old δ₁ formula. -/
theorem delta_triple (a : RawCochain V R) (i j k : V) :
    delta a [i,j,k] = a [j,k] - a [i,k] + a [i,j] := by
  simp only [delta]
  ring

omit [LinearOrder V] in
/-- The general differential on a four-vertex simplex is the old δ₂ formula. -/
theorem delta_quadruple (a : RawCochain V R) (i j k l : V) :
    delta a [i,j,k,l] = a [j,k,l] - a [i,k,l] + a [i,j,l] - a [i,j,k] := by
  simp only [delta]
  ring

/-- Read a general degree-one cycle as an edge function. -/
def readCycle1 (a : Cycle (R := R) K 1) : LowDegree.Cycle1 (R := R) (lowSkeleton K) :=
  ⟨fun i j => a.val [i,j], by
    intro i j k h
    have ha := a.property [i,j,k] h rfl
    rw [delta_triple] at ha
    exact ha⟩

/-- Read a general degree-two cycle as a triangle function. -/
def readCycle2 (a : Cycle (R := R) K 2) : LowDegree.Cycle2 (R := R) (lowSkeleton K) :=
  ⟨fun i j k => a.val [i,j,k], by
    intro i j k l h
    have ha := a.property [i,j,k,l] h rfl
    rw [delta_quadruple] at ha
    exact ha⟩

/-- Reading cycles preserves degree-one cohomology. -/
theorem read_related1 {a b : Cycle (R := R) K 1} (h : Related K 1 a b) :
    LowDegree.Related1 (lowSkeleton K) (readCycle1 K a) (readCycle1 K b) := by
  obtain ⟨u, _, h⟩ := h
  refine ⟨fun i => u [i], ?_⟩
  intro i j he
  change a.val [i,j] - b.val [i,j] = u [j] - u [i]
  simpa only [delta_pair] using h [i,j] he rfl

/-- Reading cycles preserves degree-two cohomology. -/
theorem read_related2 {a b : Cycle (R := R) K 2} (h : Related K 2 a b) :
    LowDegree.Related2 (lowSkeleton K) (readCycle2 K a) (readCycle2 K b) := by
  obtain ⟨u, _, h⟩ := h
  refine ⟨fun i j => u [i,j], ?_⟩
  intro i j k he
  change a.val [i,j,k] - b.val [i,j,k] = u [j,k] - u [i,k] + u [i,j]
  simpa only [delta_triple] using h [i,j,k] he rfl

/-- Actual comparison map in H¹. -/
def readH1 : H (R := R) K 1 → LowDegree.H1 (R := R) (lowSkeleton K) :=
  Quotient.map (readCycle1 K) (fun _ _ h => read_related1 K h)

/-- Actual comparison map in H². -/
def readH2 : H (R := R) K 2 → LowDegree.H2 (R := R) (lowSkeleton K) :=
  Quotient.map (readCycle2 K) (fun _ _ h => read_related2 K h)

/-- Extend a vertex cochain by zero outside its correct list length. -/
def writeRaw0 (a : V → R) : RawCochain V R
  | [i] => a i
  | _ => 0

/-- Extend an edge cochain by zero outside its correct list length. -/
def writeRaw1 (a : V → V → R) : RawCochain V R
  | [i,j] => a i j
  | _ => 0

/-- Extend a triangle cochain by zero outside its correct list length. -/
def writeRaw2 (a : V → V → V → R) : RawCochain V R
  | [i,j,k] => a i j k
  | _ => 0

/-- A low-degree edge cycle extends to a general cycle of degree one. -/
def writeCycle1 (a : LowDegree.Cycle1 (R := R) (lowSkeleton K)) : Cycle (R := R) K 1 :=
  ⟨writeRaw1 a.val, by
    intro s hs hn
    obtain ⟨i,j,k,rfl⟩ := List.length_eq_three.mp hn
    rw [delta_triple]
    exact a.property i j k hs⟩

/-- A low-degree triangle cycle extends to a general cycle of degree two. -/
def writeCycle2 (a : LowDegree.Cycle2 (R := R) (lowSkeleton K)) : Cycle (R := R) K 2 :=
  ⟨writeRaw2 a.val, by
    intro s hs hn
    obtain ⟨i,j,k,l,rfl⟩ := List.length_eq_four.mp hn
    rw [delta_quadruple]
    exact a.property i j k l hs⟩

/-- Extending by zero preserves degree-one boundaries and their normalization. -/
theorem write_related1 {a b : LowDegree.Cycle1 (R := R) (lowSkeleton K)}
    (h : LowDegree.Related1 (lowSkeleton K) a b) : Related K 1 (writeCycle1 K a) (writeCycle1 K b) := by
  obtain ⟨u, h⟩ := h
  refine ⟨writeRaw0 u, rfl, ?_⟩
  intro s hs hn
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hn
  rw [delta_pair]
  exact h i j hs

/-- Extending by zero preserves degree-two boundaries and their normalization. -/
theorem write_related2 {a b : LowDegree.Cycle2 (R := R) (lowSkeleton K)}
    (h : LowDegree.Related2 (lowSkeleton K) a b) : Related K 2 (writeCycle2 K a) (writeCycle2 K b) := by
  obtain ⟨u, h⟩ := h
  refine ⟨writeRaw1 u, rfl, ?_⟩
  intro s hs hn
  obtain ⟨i,j,k,rfl⟩ := List.length_eq_three.mp hn
  rw [delta_triple]
  exact h i j k hs

/-- Inverse comparison map in H¹. -/
def writeH1 : LowDegree.H1 (R := R) (lowSkeleton K) → H (R := R) K 1 :=
  Quotient.map (writeCycle1 K) (fun _ _ h => write_related1 K h)

/-- Inverse comparison map in H². -/
def writeH2 : LowDegree.H2 (R := R) (lowSkeleton K) → H (R := R) K 2 :=
  Quotient.map (writeCycle2 K) (fun _ _ h => write_related2 K h)

/-- Reading after extension recovers every low-degree H¹ class. -/
theorem read_write_H1 (a : LowDegree.H1 (R := R) (lowSkeleton K)) : readH1 K (writeH1 K a) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply congrArg (Quotient.mk (LowDegree.setoid1 (lowSkeleton K)))
  apply Subtype.ext
  funext i j
  rfl

/-- Reading after extension recovers every low-degree H² class. -/
theorem read_write_H2 (a : LowDegree.H2 (R := R) (lowSkeleton K)) : readH2 K (writeH2 K a) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply congrArg (Quotient.mk (LowDegree.setoid2 (lowSkeleton K)))
  apply Subtype.ext
  funext i j k
  rfl

/-- Extending after reading changes only irrelevant lists in degree one. -/
theorem write_read_H1 (a : H (R := R) K 1) : writeH1 K (readH1 K a) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply Quotient.sound
  apply related_of_agree K 1
  intro s _ hn
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hn
  rfl

/-- Extending after reading changes only irrelevant lists in degree two. -/
theorem write_read_H2 (a : H (R := R) K 2) : writeH2 K (readH2 K a) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply Quotient.sound
  apply related_of_agree K 2
  intro s _ hn
  obtain ⟨i,j,k,rfl⟩ := List.length_eq_three.mp hn
  rfl

/-- **Comparison theorem:** both presentations have exactly the same degree-one classes. -/
def h1Equiv : H (R := R) K 1 ≃ LowDegree.H1 (R := R) (lowSkeleton K) where
  toFun := readH1 K
  invFun := writeH1 K
  left_inv := write_read_H1 K
  right_inv := read_write_H1 K

/-- **Comparison theorem:** both presentations have exactly the same degree-two classes. -/
def h2Equiv : H (R := R) K 2 ≃ LowDegree.H2 (R := R) (lowSkeleton K) where
  toFun := readH2 K
  invFun := writeH2 K
  left_inv := write_read_H2 K
  right_inv := read_write_H2 K

/-- **Cup comparison:** general AW descends to precisely the earlier (1,1) quotient product. -/
theorem cup_comparison (a b : H (R := R) K 1) :
    readH2 K (cupClass K 1 1 a b) =
      LowDegree.cupClass (lowSkeleton K) (readH1 K a) (readH1 K b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply congrArg (Quotient.mk (LowDegree.setoid2 (lowSkeleton K)))
  apply Subtype.ext
  funext i j k
  rfl

end TopoAtlas.Cohomology.Comparison
