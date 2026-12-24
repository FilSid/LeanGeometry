module

import LeanGeometry.GMT.QValued.DLSCubeWeights
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCubeWeights
open LeanGeometry.QValued Set Metric

variable {m : ℕ} {a x y : Source m} {R : ℝ}
local notation "X" => Source m
local notation "I" => Fin m × Bool
local notation "C" => dlsClosedCube a R
local notation "F" => dlsCubeFace a R
local notation "δ" => dlsCubeDepth a R
local notation "w" => dlsCubeWeight a R
variable [NeZero m]

example (hR : 0 < R) (hx : x ∈ C) :
    ∃ i : I, dist (F i x) x = δ x :=
  dlsCubeFace_nearest hR hx

example (hR : 0 < R) (hx : x ∈ C) (hdx : 0 < δ x) :
    (∑ i, w x i) = 1 ∧ (∀ i, 0 ≤ w x i) ∧ ∀ i, 0 < w x i → dist (F i x) x < 2 * δ x :=
  ⟨dlsCubeWeight_sum hR hx hdx,dlsCubeWeight_nonneg a R x,fun _ => dlsCubeWeight_support hR hx⟩

example (hR : 0 < R) (hx : x ∈ C) (hy : y ∈ C)
    (hdx : 0 < δ x) (hdy : 0 < δ y) :
    δ x * (∑ i, |w x i - w y i|) ≤ 12 * dist x y :=
  dlsCubeWeight_variation hR hx hy hdx hdy

assert_no_sorry LeanGeometry.QValued.dlsClosedCube
assert_no_sorry LeanGeometry.QValued.dlsCubeFace
assert_no_sorry LeanGeometry.QValued.dlsCubeDepth
assert_no_sorry LeanGeometry.QValued.dlsCubeFace_lipschitz
assert_no_sorry LeanGeometry.QValued.dlsCubeDepth_lipschitz
assert_no_sorry LeanGeometry.QValued.dlsCubeDepth_nonneg
assert_no_sorry LeanGeometry.QValued.dlsCubeFace_dist
assert_no_sorry LeanGeometry.QValued.dlsCubeFace_mem
assert_no_sorry LeanGeometry.QValued.dlsClosedCube_isClosed
assert_no_sorry LeanGeometry.QValued.dlsCubeDepth_le_face
assert_no_sorry LeanGeometry.QValued.dlsCubeFace_sum_sq
assert_no_sorry LeanGeometry.QValued.dlsCubeDepth_eq_zero_iff
assert_no_sorry LeanGeometry.QValued.dlsCubeFace_nearest
assert_no_sorry LeanGeometry.QValued.dlsCubeWeight
assert_no_sorry LeanGeometry.QValued.dlsCubeWeight_nonneg
assert_no_sorry LeanGeometry.QValued.dlsCubeWeight_sum
assert_no_sorry LeanGeometry.QValued.dlsCubeWeight_support
assert_no_sorry LeanGeometry.QValued.dlsCubeWeight_variation

end LeanGeometryTests.QValuedCubeWeights
