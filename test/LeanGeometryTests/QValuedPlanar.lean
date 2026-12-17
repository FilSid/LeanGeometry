module

import LeanGeometry.GMT.QValued.DLSComplexPlanar
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedPlanar
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory
example {n : ℕ} {h : ℝ → Source n}
    (hh : AbsolutelyContinuousOnInterval h 0 (2 * Real.pi))
    (hp : h (2 * Real.pi) = h 0)
    (hd : MemLp (deriv h) 2 (volume.restrict (Icc 0 (2 * Real.pi)))) :
    (∫ t in Icc 0 (2 * Real.pi), ‖h t - dlsLoopMean h‖^2) ≤
      ∫ t in Icc 0 (2 * Real.pi), ‖deriv h t‖^2 :=
  dls_loop_wirtinger hh hp hd

example {n Q : ℕ} [NeZero n] {g : ℝ → Sym (Source n) Q}
    {D : ℝ} (hQ : 0 < Q) (hg : HasCircleEnergy g D) :
    ∃ (F : Source 2 → Sym (Source n) Q) (e : ℝ), HasDirichletEnergy (ball (0:Source 2) 1) F e ∧
      HasSobolevTrace (dlsUnitBall (Source 2)) F F ∧
      (∀ t ∈ Icc 0 (2 * Real.pi), F (dlsUnitCircle t) = g t) ∧ e ≤ Q * D :=
  dls_planar_competitor hQ hg

example {n Q : ℕ} [NeZero n] {f a : Source 2 → Sym (Source n) Q} {d D : ℝ}
    (hQ : 0 < Q) (hm : IsDirMinimizing (dlsUnitBall (Source 2)) f)
    (hf : HasDirichletEnergy (ball (0:Source 2) 1) f d)
    (ht : HasSobolevTrace (dlsUnitBall (Source 2)) f a)
    (hg : HasCircleEnergy (a ∘ dlsUnitCircle) D) : d ≤ Q * D :=
  dls_proposition_3_10_unit_disk hQ hm hf ht hg

end

assert_no_sorry LeanGeometry.QValued.dls_ac_integration_by_parts
assert_no_sorry LeanGeometry.QValued.dls_loop_memLp
assert_no_sorry LeanGeometry.QValued.dls_loop_wirtinger_zero
assert_no_sorry LeanGeometry.QValued.dlsLoopMean
assert_no_sorry LeanGeometry.QValued.dls_loop_wirtinger
assert_no_sorry LeanGeometry.QValued.dlsAngle
assert_no_sorry LeanGeometry.QValued.dlsPhase
assert_no_sorry LeanGeometry.QValued.dlsPhase_zero
assert_no_sorry LeanGeometry.QValued.dlsPhase_period
assert_no_sorry LeanGeometry.QValued.dlsPhase_norm
assert_no_sorry LeanGeometry.QValued.dlsPhase_smooth
assert_no_sorry LeanGeometry.QValued.dlsAngle_mem
assert_no_sorry LeanGeometry.QValued.dlsPhase_dlsAngle
assert_no_sorry LeanGeometry.QValued.dlsAngle_phase
assert_no_sorry LeanGeometry.QValued.dls_polar_disk
assert_no_sorry LeanGeometry.QValued.dls_polar_measure
assert_no_sorry LeanGeometry.QValued.dlsAngle_integral
assert_no_sorry LeanGeometry.QValued.dlsAngle_integrable
assert_no_sorry LeanGeometry.QValued.dlsAngle_memLp
assert_no_sorry LeanGeometry.QValued.dlsTangent
assert_no_sorry LeanGeometry.QValued.dlsTangent_norm
assert_no_sorry LeanGeometry.QValued.dlsPhase_deriv
assert_no_sorry LeanGeometry.QValued.dlsTangent_deriv
assert_no_sorry LeanGeometry.QValued.dlsFrame_expand
assert_no_sorry LeanGeometry.QValued.dlsRadial
assert_no_sorry LeanGeometry.QValued.dlsRadialFrame
assert_no_sorry LeanGeometry.QValued.dlsRadialFrame_apply
assert_no_sorry LeanGeometry.QValued.dlsRadial_phase
assert_no_sorry LeanGeometry.QValued.dlsRadialFrame_density
assert_no_sorry LeanGeometry.QValued.dlsRadial_memLp
assert_no_sorry LeanGeometry.QValued.dlsRadialFrame_memLp
assert_no_sorry LeanGeometry.QValued.dlsRadial_energy
assert_no_sorry LeanGeometry.QValued.dlsRadial_gradient
assert_no_sorry LeanGeometry.QValued.dlsInteriorDensity_le_nhds
assert_no_sorry LeanGeometry.QValued.dlsLoopFill
assert_no_sorry LeanGeometry.QValued.dlsLoopFill_boundary
assert_no_sorry LeanGeometry.QValued.dlsLoopFill_continuousAt
assert_no_sorry LeanGeometry.QValued.dlsLoopFill_gradient
assert_no_sorry LeanGeometry.QValued.dls_planar_filling
assert_no_sorry LeanGeometry.QValued.HasCircleEnergy.add_of_split
assert_no_sorry LeanGeometry.QValued.IsCircleCover.planar_competitor
assert_no_sorry LeanGeometry.QValued.dls_planar_competitor
assert_no_sorry LeanGeometry.QValued.dlsUnitCircle_surj
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_10_unit_disk

end LeanGeometryTests.QValuedPlanar
