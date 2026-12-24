module

import LeanGeometry.GMT.QValued.DLSHomogeneity
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedHomogeneity
open LeanGeometry.QValued MeasureTheory Filter Metric Set Topology TopologicalSpace Bornology
open scoped ENNReal NNReal RealInnerProductSpace
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))


variable {x y : Source m} {r R α : ℝ}

example (hf : MemMetricSobolev (ball x R) 2 f) (hc : ContinuousOn f (ball x R))
    (h : ∀ᵐ z ∂volume.restrict (ball x R), ∀ b M, HasApproxQFDerivAt f b M z →
      ∀ i, M i (z-x) = α • b i) : IsDLSHomogeneous f x R α :=
  dls_homogeneous_of_euler hf hc h

example [NeZero m] (hR : 0 < R)
    (h : IsDirMinimizing (⟨ball x R,isOpen_ball⟩ : Opens (Source m)) f)
    (hc : ContinuousOn f (ball x R)) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s) :
    (∀ s ∈ Ioo 0 R, dlsFrequency f x s = α) ↔ ∀ y ∈ ball x R,
      ∀ t : ℝ, 0 < t → x + t • (y-x) ∈ ball x R →
        f (x + t • (y-x)) = dilate (t ^ α) (f y) :=
  dls_corollary_3_16 isBounded_ball h hc hR Subset.rfl hp

example [NeZero m] (hR : 0 < R)
    (h : IsDirMinimizing (⟨ball x R,isOpen_ball⟩ : Opens (Source m)) f)
    (hc : ContinuousOn f (closedBall x R)) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    (ha : 0 ≤ α) :
    (∀ s ∈ Ioo 0 R, dlsFrequency f x s = α) ↔ ∀ y ∈ closedBall x R,
      f y = dilate ((dist y x / R) ^ α) (f (x + R • dlsRadialUnit x y)) :=
  dls_formula_3_41 isBounded_ball h (hc.mono ball_subset_closedBall) hR Subset.rfl hp hc ha

example (h : IsDLSHomogeneous f x R α) (hR : 0 < R) (ha : 0 < α) :
    f x = Sym.replicate Q 0 :=
  h.center hR ha

example (h : IsDLSHomogeneous f x R α) (hr : r ∈ Ioo 0 R)
    {t : ℝ} (ht : t ∈ Ioo 0 R) :
    dlsHeight f x t = (t / r) ^ (((m-1 : ℕ):ℝ) + α * 2) * dlsHeight f x r :=
  h.height hr ht

assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.closed
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.boundary
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.center
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.boundary_of_pos
assert_no_sorry LeanGeometry.QValued.dls_homogeneous_iff_boundary
assert_no_sorry LeanGeometry.QValued.dls_formula_3_41
assert_no_sorry LeanGeometry.QValued.HasQFDerivAt.euler_coordinate
assert_no_sorry LeanGeometry.QValued.dls_weak_euler_coordinate
assert_no_sorry LeanGeometry.QValued.dls_euler_test_dilation
assert_no_sorry LeanGeometry.QValued.dls_homogeneous_of_euler
assert_no_sorry LeanGeometry.QValued.dls_homogeneous_of_frequency
assert_no_sorry LeanGeometry.QValued.dls_dilate_lipschitz
assert_no_sorry LeanGeometry.QValued.dls_matchingDist_dilate
assert_no_sorry LeanGeometry.QValued.dls_dilate_zero
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.ray
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.height
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.frequency
assert_no_sorry LeanGeometry.QValued.dls_corollary_3_16
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous
assert_no_sorry LeanGeometry.QValued.dls_zero_of_ae_spheres
assert_no_sorry LeanGeometry.QValued.dls_radial_euler_of_frequency
assert_no_sorry LeanGeometry.QValued.dls_integral_dilation
assert_no_sorry LeanGeometry.QValued.dls_inverse_ball_homothety
assert_no_sorry LeanGeometry.QValued.dls_euler_scalar
assert_no_sorry LeanGeometry.QValued.dls_euler_weak_test

end LeanGeometryTests.QValuedHomogeneity
