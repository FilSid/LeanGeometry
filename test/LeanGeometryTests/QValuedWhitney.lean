module

import LeanGeometry.GMT.QValued.Lipschitz
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedWhitney
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
example (m Q : ℕ) (hQ : 0 < Q) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin m)))
      (f : EuclideanSpace ℝ (Fin m) → Sym (EuclideanSpace ℝ (Fin n)) Q) (K : ℝ≥0),
      LipschitzOnWith K f B →
      ∃ g : EuclideanSpace ℝ (Fin m) → Sym (EuclideanSpace ℝ (Fin n)) Q,
        LipschitzWith (C*K) g ∧ EqOn f g B ∧
          (B.Nonempty → ∀ (P : EuclideanSpace ℝ (Fin n)) (R : ℝ),
            (∀ x ∈ B, matchingDist (f x) (Sym.replicate Q P) ≤ R) →
            ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ R) :=
  dls_theorem_1_7 m Q hQ

example (Q : ℕ) (hQ : 0 < Q) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (B : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → Sym E Q) (K : ℝ≥0),
      IsClosed B → B.Nonempty → LipschitzOnWith K f B →
      ∃ g : (Fin 3 → ℝ) → Sym E Q, LipschitzWith (C*K) g ∧ EqOn f g B :=
  matching_extend_closed_uniform (Fin 3 → ℝ) Q hQ

end

assert_no_sorry LeanGeometry.QValued.Whitney.Face
assert_no_sorry LeanGeometry.QValued.Whitney.Face.peak_mem
assert_no_sorry LeanGeometry.QValued.Whitney.vertex
assert_no_sorry LeanGeometry.QValued.Whitney.vertex_face
assert_no_sorry LeanGeometry.QValued.Whitney.Face.dist_le_one
assert_no_sorry LeanGeometry.QValued.Whitney.Filling
assert_no_sorry LeanGeometry.QValued.Whitney.Filling.cross
assert_no_sorry LeanGeometry.QValued.Whitney.Boundary
assert_no_sorry LeanGeometry.QValued.Whitney.Boundary.restrict
assert_no_sorry LeanGeometry.QValued.Whitney.Boundary.nonempty
assert_no_sorry LeanGeometry.QValued.Whitney.Face.direction
assert_no_sorry LeanGeometry.QValued.Whitney.Boundary.direction_dist
assert_no_sorry LeanGeometry.QValued.Whitney.Boundary.direction_self
assert_no_sorry LeanGeometry.QValued.Whitney.exists_weights
assert_no_sorry LeanGeometry.QValued.Whitney.exists_filling
assert_no_sorry LeanGeometry.QValued.matching_extend_closed_uniform
assert_no_sorry LeanGeometry.QValued.dls_theorem_1_7

end LeanGeometryTests.QValuedWhitney
