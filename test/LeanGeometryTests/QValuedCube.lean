module

import LeanGeometry.GMT.QValued.DLSCubeEuclidean
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCube
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
example {m n Q : ℕ} [NeZero m] {K : ℝ≥0} {R : ℝ}
    (a : EuclideanSpace ℝ (Fin m)) (hQ : 0 < Q) (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin m) → Sym (EuclideanSpace ℝ (Fin n)) Q)
    (hf : LipschitzOnWith K f (frontier {x | ∀ i, |x i - a i| ≤ R})) :
    ∃ g : EuclideanSpace ℝ (Fin m) → Sym (EuclideanSpace ℝ (Fin n)) Q,
      LipschitzWith (16 * (Q:ℝ≥0)^2 * (K * NNReal.sqrt m)) g ∧
      EqOn f g (frontier {x | ∀ i, |x i - a i| ≤ R}) ∧
      ∀ (P : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        (∀ x ∈ frontier {x | ∀ i, |x i - a i| ≤ R}, matchingDist (f x) (Sym.replicate Q P) ≤ r) →
        ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ r :=
  dls_homotopy_euclidean_cube a hQ hR f hf

end

assert_no_sorry LeanGeometry.QValued.euclideanCube_frontier
assert_no_sorry LeanGeometry.QValued.dls_homotopy_euclidean_cube

end LeanGeometryTests.QValuedCube
