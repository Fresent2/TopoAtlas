import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Two compositions and commutativity of higher homotopy groups

The elementary argument below is proved directly. The topological application
reuses mathlib's verified cube-loop construction, whose provenance is recorded.
-/

namespace TopoAtlas.Homotopy

/-- Two unital compositions satisfying the interchange law. -/
structure DoubleComposition (A : Type*) where
  horizontal : A → A → A
  vertical : A → A → A
  unit : A
  h_left : ∀ a, horizontal unit a = a
  h_right : ∀ a, horizontal a unit = a
  v_left : ∀ a, vertical unit a = a
  v_right : ∀ a, vertical a unit = a
  interchange : ∀ a b c d,
    vertical (horizontal a b) (horizontal c d) =
      horizontal (vertical a c) (vertical b d)

namespace DoubleComposition

variable {A : Type*} (D : DoubleComposition A)

/-- Interchange and a common unit force the two operations to agree. -/
theorem operations_agree (a b : A) : D.horizontal a b = D.vertical a b := by
  have h := D.interchange a D.unit D.unit b
  simpa only [D.h_left, D.h_right, D.v_left, D.v_right] using h.symm

/-- **Core theorem:** the common operation is commutative. -/
theorem horizontal_commutative (a b : A) : D.horizontal a b = D.horizontal b a := by
  have h := D.interchange D.unit a b D.unit
  simpa only [D.h_left, D.h_right, D.v_left, D.v_right,
    ← D.operations_agree] using h

/-- The vertical operation is also commutative. -/
theorem vertical_commutative (a b : A) : D.vertical a b = D.vertical b a := by
  rw [← D.operations_agree, ← D.operations_agree]
  exact D.horizontal_commutative a b

/-- Associativity is a consequence, not an assumption, of interchange. -/
theorem horizontal_associative (a b c : A) :
    D.horizontal (D.horizontal a b) c = D.horizontal a (D.horizontal b c) := by
  have h := D.interchange a b D.unit c
  simpa only [D.h_left, D.h_right, D.v_left, D.v_right,
    ← D.operations_agree] using h

end DoubleComposition

/-- Mathlib's verified commutativity of the `(n+2)`nd homotopy group.
This theorem is a transparent reuse bridge, not an original project result. -/
theorem higher_homotopy_commutative {X : Type*} [TopologicalSpace X]
    (x : X) (n : ℕ) (a b : HomotopyGroup.Pi (n + 2) X x) : a * b = b * a :=
  mul_comm a b

end TopoAtlas.Homotopy
