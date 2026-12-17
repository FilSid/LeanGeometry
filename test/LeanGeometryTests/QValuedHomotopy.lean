module

import LeanGeometry.GMT.QValued.DLSCubeHomotopy
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedHomotopy
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {K : ℝ≥0} {R : ℝ}
example [NeZero m] (a : EuclideanSpace ℝ (Fin m)) (hQ : 0 < Q) (hR : 0 < R)
    (f : sphere a R → Sym (EuclideanSpace ℝ (Fin n)) Q) (hf : LipschitzWith K f) :
    ∃ g : EuclideanSpace ℝ (Fin m) → Sym (EuclideanSpace ℝ (Fin n)) Q,
      LipschitzWith (16 * (Q:ℝ≥0)^2 * K) g ∧
      (∀ x : sphere a R, g x = f x) ∧
      ∀ (P : EuclideanSpace ℝ (Fin n)) (r : ℝ), (∀ x, matchingDist (f x) (Sym.replicate Q P) ≤ r) →
        ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ r :=
  dls_homotopy_lemma hQ hR f hf

example [NeZero m] (a : Fin m → ℝ) (hQ : 0 < Q) (hR : 0 < R)
    (f : sphere a R → Sym (EuclideanSpace ℝ (Fin n)) Q) (hf : LipschitzWith K f) :
    ∃ g : (Fin m → ℝ) → Sym (EuclideanSpace ℝ (Fin n)) Q,
      LipschitzWith (16 * (Q:ℝ≥0)^2 * K) g ∧
      (∀ x : sphere a R, g x = f x) ∧
      ∀ (P : EuclideanSpace ℝ (Fin n)) (r : ℝ), (∀ x, matchingDist (f x) (Sym.replicate Q P) ≤ r) →
        ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ r :=
  dls_homotopy_lemma hQ hR f hf

end

assert_no_sorry LeanGeometry.QValued.radialSheets
assert_no_sorry LeanGeometry.QValued.radialSheets_one
assert_no_sorry LeanGeometry.QValued.radialSheets_dist
assert_no_sorry LeanGeometry.QValued.matching_cone_homotopy
assert_no_sorry LeanGeometry.QValued.dls_homotopy_lemma

end LeanGeometryTests.QValuedHomotopy
