import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Degree-one cocycles and change of local frames

We work on a truncated nerve whose one-skeleton is complete and whose
specified two-faces are given by `face`. There is no assertion here that an
arbitrary topological cover has this nerve, or that its cohomology has
already been compared to singular cohomology. The coefficient group is
arbitrary; `ZMod 2` is the orientation-sign case.
-/

namespace TopoAtlas.CechOne

variable {V A : Type*} [AddCommGroup A]

/-- Degree-one cocycles on a complete one-skeleton with specified two-faces. -/
structure Cocycle (face : V → V → V → Prop) (A : Type*) [AddCommGroup A] where
  val : V → V → A
  diagonal : ∀ i, val i i = 0
  skew : ∀ i j, val j i = -val i j
  triangle : ∀ i j k, face i j k → val i j + val j k = val i k

variable {face : V → V → V → Prop}

@[ext]
theorem cocycle_ext {a b : Cocycle face A}
    (h : ∀ i j, a.val i j = b.val i j) : a = b := by
  cases a
  cases b
  congr
  funext i j
  exact h i j

/-- The zero transition-sign cocycle. -/
def zero : Cocycle face A where
  val _ _ := 0
  diagonal _ := rfl
  skew _ _ := (neg_zero).symm
  triangle _ _ _ _ := zero_add _

/-- Change local frames by a vertex-valued zero-cochain. -/
def gauge (a : Cocycle face A) (b : V → A) : Cocycle face A where
  val i j := b i + a.val i j - b j
  diagonal i := by rw [a.diagonal]; abel
  skew i j := by rw [a.skew]; abel
  triangle i j k hf := by
    have ht := a.triangle i j k hf
    calc
      (b i + a.val i j - b j) + (b j + a.val j k - b k)
          = b i + (a.val i j + a.val j k) - b k := by abel
      _ = b i + a.val i k - b k := by rw [ht]

/-- Applying the zero change of frames does nothing. -/
theorem gauge_zero (a : Cocycle face A) : gauge a (fun _ => 0) = a := by
  ext i j
  simp [gauge]

/-- Two changes of frames add. -/
theorem gauge_add (a : Cocycle face A) (b c : V → A) :
    gauge (gauge a b) c = gauge a (fun i => b i + c i) := by
  ext i j
  simp only [gauge]
  abel

/-- A change of frames is invertible. -/
theorem gauge_inverse (a : Cocycle face A) (b : V → A) :
    gauge (gauge a b) (fun i => -b i) = a := by
  rw [gauge_add]
  simpa using gauge_zero a

/-- Cohomologous cocycles differ by a change of local frames. -/
def Related (a a' : Cocycle face A) : Prop :=
  ∃ b : V → A, gauge a b = a'

/-- Reflexivity of the cohomology relation. -/
theorem related_refl (a : Cocycle face A) : Related a a :=
  ⟨fun _ => 0, gauge_zero a⟩

/-- Symmetry of the cohomology relation. -/
theorem related_symm {a a' : Cocycle face A} (h : Related a a') : Related a' a := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨fun i => -b i, gauge_inverse a b⟩

/-- Transitivity of the cohomology relation. -/
theorem related_trans {a b c : Cocycle face A} (h : Related a b) (h' : Related b c) :
    Related a c := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨fun i => u i + v i, (gauge_add a u v).symm⟩

/-- The cohomology relation is an actual equivalence relation. -/
def cocycleSetoid (face : V → V → V → Prop) (A : Type*) [AddCommGroup A] :
    Setoid (Cocycle face A) where
  r := Related
  iseqv := ⟨related_refl, related_symm, related_trans⟩

/-- The degree-one quotient by changes of local frames. -/
abbrev Class (face : V → V → V → Prop) (A : Type*) [AddCommGroup A] :=
  Quotient (cocycleSetoid face A)

/-- The cohomology class of transition data. -/
def classOf (a : Cocycle face A) : Class face A := Quotient.mk _ a

/-- **Core theorem:** changing local frames does not change the class. -/
theorem class_gauge_invariant (a : Cocycle face A) (b : V → A) :
    classOf (gauge a b) = classOf a := by
  apply Quotient.sound
  exact related_symm ⟨b, rfl⟩

/-- Equality of classes detects exactly the change-of-frame relation. -/
theorem class_eq_iff (a b : Cocycle face A) : classOf a = classOf b ↔ Related a b :=
  Quotient.eq

/-- A trivial class is equivalent to a global consistent choice of frames. -/
theorem class_trivial_iff (a : Cocycle face A) :
    classOf a = classOf (zero : Cocycle face A) ↔
      ∃ b : V → A, ∀ i j, a.val i j = b j - b i := by
  rw [class_eq_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro i j
    have h := congrArg (fun c : Cocycle face A => c.val i j) hb
    change b i + a.val i j - b j = 0 at h
    have h' : b i + a.val i j = b j := sub_eq_zero.mp h
    calc
      a.val i j = (b i + a.val i j) - b i := by abel
      _ = b j - b i := by rw [h']
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    ext i j
    change b i + a.val i j - b j = 0
    rw [hb]
    abel

/-- Holonomy around a triangular loop (which need not be a filled face). -/
def holonomy (a : Cocycle face A) (i j k : V) : A :=
  a.val i j + a.val j k + a.val k i

/-- Gauge transformations preserve loop holonomy. -/
theorem holonomy_gauge (a : Cocycle face A) (b : V → A) (i j k : V) :
    holonomy (gauge a b) i j k = holonomy a i j k := by
  simp only [holonomy, gauge]
  abel

/-- A loop bounding one of the declared two-faces has zero holonomy. -/
theorem holonomy_face (a : Cocycle face A) (i j k : V) (h : face i j k) :
    holonomy a i j k = 0 := by
  unfold holonomy
  rw [a.triangle i j k h, a.skew i k]
  exact add_neg_cancel (a.val i k)

/-- A nonzero loop holonomy is an obstruction to trivializing the cocycle. -/
theorem nonzero_holonomy_obstructs_triviality (a : Cocycle face A) (i j k : V)
    (h : holonomy a i j k ≠ 0) :
    classOf a ≠ classOf (zero : Cocycle face A) := by
  intro hc
  obtain ⟨b, hb⟩ := (class_eq_iff a zero).1 hc
  have hz : holonomy (gauge a b) i j k = 0 := by
    rw [hb]
    simp [holonomy, zero]
  exact h ((holonomy_gauge a b i j k).symm.trans hz)

/-- A vertex map preserving filled triangles pulls cocycles back. -/
def pullback {W : Type*} {otherFace : W → W → W → Prop}
    (f : W → V) (hf : ∀ i j k, otherFace i j k → face (f i) (f j) (f k))
    (a : Cocycle face A) : Cocycle otherFace A where
  val i j := a.val (f i) (f j)
  diagonal i := a.diagonal (f i)
  skew i j := a.skew (f i) (f j)
  triangle i j k h := a.triangle (f i) (f j) (f k) (hf i j k h)

/-- Pullback commutes with changing local frames. -/
theorem pullback_gauge {W : Type*} {otherFace : W → W → W → Prop}
    (f : W → V) (hf : ∀ i j k, otherFace i j k → face (f i) (f j) (f k))
    (a : Cocycle face A) (b : V → A) :
    pullback f hf (gauge a b) = gauge (pullback f hf a) (fun i => b (f i)) := by
  ext i j
  rfl

/-- Pullback is well-defined on the quotient of cocycles. -/
def pullbackClass {W : Type*} {otherFace : W → W → W → Prop}
    (f : W → V) (hf : ∀ i j k, otherFace i j k → face (f i) (f j) (f k)) :
    Class face A → Class otherFace A :=
  Quotient.map (pullback f hf) (by
    intro a a' h
    obtain ⟨b, rfl⟩ := h
    exact ⟨fun i => b (f i), (pullback_gauge f hf a b).symm⟩)

end TopoAtlas.CechOne
