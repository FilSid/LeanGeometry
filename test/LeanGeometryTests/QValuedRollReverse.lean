module

import LeanGeometry.GMT.QValued.DLSRollReverse
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedRollReverse
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n P K Q : ℕ} [NeZero n] [NeZero Q] [NeZero K] [NeZero P]
  {ζ : Source 2 → Sym (Source n) K} {f : Source 2 → Sym (Source n) Q}
local notation "B" => ball (0:Source 2) 1
local notation "B₁" => closedBall (0:Source 2) 1
local notation "U" => dlsUnitBall (Source 2)

example {D : ℝ} (hf : HasDirichletEnergy B f D) (hc : ContinuousOn f B₁) :
    HasDirichletEnergy B (f ∘ dlsPowerPoint P) (P * D) :=
  hf.power (NeZero.pos P) hc

example (hb : DLSBranchBound P ζ f) (h : P*K=Q)
    (hc : ContinuousOn ζ B₁) (hfc : ContinuousOn f B₁)
    (he : EqOn (dlsRoll h ζ) f B) (hf : IsDirMinimizing U f) :
    IsDirMinimizing U ζ :=
  hb.minimizing h hc hfc he hf

assert_no_sorry LeanGeometry.QValued.dlsPower_chart
assert_no_sorry LeanGeometry.QValued.dlsPower_local_line
assert_no_sorry LeanGeometry.QValued.dls_scalar_bound_of_local
assert_no_sorry LeanGeometry.QValued.dlsPower_quasiMeasurePreserving
assert_no_sorry LeanGeometry.QValued.DLSBallGradient.power
assert_no_sorry LeanGeometry.QValued.dls_scalar_bound_of_punctured
assert_no_sorry LeanGeometry.QValued.dlsPowerPoint
assert_no_sorry LeanGeometry.QValued.dlsOrbitPoint
assert_no_sorry LeanGeometry.QValued.dlsOrbitPoint_norm
assert_no_sorry LeanGeometry.QValued.dlsOrbitPoint_zero
assert_no_sorry LeanGeometry.QValued.dlsPowerPoint_norm
assert_no_sorry LeanGeometry.QValued.dlsPowerPoint_orbit
assert_no_sorry LeanGeometry.QValued.dlsRoll_power_val
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.power
assert_no_sorry LeanGeometry.QValued.dls_branch_memMetric
assert_no_sorry LeanGeometry.QValued.DLSBranchBound
assert_no_sorry LeanGeometry.QValued.DLSBranchBound.energy_le
assert_no_sorry LeanGeometry.QValued.DLSBranchBound.minimizing
assert_no_sorry LeanGeometry.QValued.dls_weak_line_of_local_punctured
assert_no_sorry LeanGeometry.QValued.dls_weak_line_on_punctured

end LeanGeometryTests.QValuedRollReverse
