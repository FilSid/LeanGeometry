module

import LeanGeometry.GMT.QValued.DLSTwoRayInvariance
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedTwoRay
open LeanGeometry.QValued MeasureTheory Filter Metric Set Topology TopologicalSpace Bornology
open scoped ENNReal NNReal RealInnerProductSpace
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))


variable {x y : Source m} {r R α : ℝ}


example [NeZero Q] [NeZero m] (ht : IsDLSTangent f α)
    (hc : ∀ y, sheetBarycenter (f y) = 0) (V : Submodule ℝ (Source m))
    (hV : ∀ y, ∀ z ∈ V, f (y + z) = f y) : Module.finrank ℝ V + 1 < m :=
  ht.invariance_dim_lt hc V hV

example [NeZero Q] {g : Source 2 → Sym (Source n) Q} (ht : IsDLSTangent g α)
    (hc : ∀ y, sheetBarycenter (g y) = 0) {w : Source 2} (hw : w ≠ 0)
    (h : ∀ (y : Source 2) (s : ℝ), g (y + s • w) = g y) : False :=
  ht.not_planar_invariant hc hw h

example (A : Sym (Source n) Q) (hA : A ≠ Sym.replicate Q 0)
    (ht : 0 ≤ r) : dlsRayScale A (dilate r A) = r :=
  dlsRayScale_self hA ht

assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.factor_of_join
assert_no_sorry LeanGeometry.QValued.dls_dilate_at_zero
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.two_ray_factor
assert_no_sorry LeanGeometry.QValued.IsDLSTangent.invariance_dim_lt
assert_no_sorry LeanGeometry.QValued.IsDLSTangent.not_planar_invariant
assert_no_sorry LeanGeometry.QValued.dls_two_ray_rigidity
assert_no_sorry LeanGeometry.QValued.dls_ray_factor_bound
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.lipschitz_sym
assert_no_sorry LeanGeometry.QValued.dls_split_energy_of_bound
assert_no_sorry LeanGeometry.QValued.dls_dilate_dist_le
assert_no_sorry LeanGeometry.QValued.dls_ray_norm
assert_no_sorry LeanGeometry.QValued.dlsRayScale
assert_no_sorry LeanGeometry.QValued.dlsRayScale_self
assert_no_sorry LeanGeometry.QValued.dls_two_ray_extension

end LeanGeometryTests.QValuedTwoRay
