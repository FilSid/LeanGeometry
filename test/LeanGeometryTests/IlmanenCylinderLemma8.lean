module

import LeanGeometry.Ilmanen1995.CylinderLemma8
import Mathlib.Util.AssertNoSorry

/-! # Testing the two time arguments of Lemma 8(c) on arbitrary subsequences -/

namespace LeanGeometryTests.ShrinkingCylinder

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ShrinkingCylinder
open MeasureTheory Set Function Filter Metric Topology
open scoped ENNReal Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

theorem lemma8_client (k : ℕ → ℝ) (hp : ∀ n, 0 < k n)
    (hz : Tendsto k atTop (𝓝 0)) (j : ℕ → ℕ) (hj : StrictMono j) :
    (∃ P H, HasSpatialBrakkeEvolution original P H) ∧
    (∀ z : E, ∀ r > 0, original 0 (ball z r) ≤ ENNReal.ofReal (8 * Real.pi * r^2)) ∧
    (∀ t : ℝ, VagueMeasureTendsto
      (fun n ↦ parabolicAreaFlowRescale 0 1 (k (j n)) original t) atTop (tangent t)) ∧
    (∀ t < 0, Tendsto (fun u ↦ surfaceGaussianMass (original u) 0 1 u)
      (𝓝[<] 1) (𝓝 (surfaceGaussianMass (tangent t) 0 0 t))) ∧
    ¬ Tendsto (fun u ↦ surfaceGaussianMass (original u) 0 1 u)
      (𝓝[<] 1) (𝓝 (surfaceGaussianMass (tangent (-9)) 0 0 (-1))) := by
  obtain ⟨h,h6,hz',_,_,_,d,_,_,_,_,hG,hlt,_⟩ := lemma8c_counterexample
  refine ⟨h,h6,fun t ↦ (hz' (k ∘ j) (fun n ↦ hp (j n)) (hz.comp hj.tendsto_atTop) t).2.2,
    fun t ht ↦ ?_,fun h' ↦ hlt.ne (tendsto_nhds_unique h' hG.1)⟩
  rw [(hG.2 t ht).1]
  exact hG.1

assert_no_sorry LeanGeometry.Ilmanen1995.shrinkerTestRate
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.integrable_to_extinction
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.drop_at_extinction
assert_no_sorry LeanGeometry.Ilmanen1995.extinguished
assert_no_sorry LeanGeometry.Ilmanen1995.HasSpatialBrakkeData
assert_no_sorry LeanGeometry.Ilmanen1995.HasSpatialBrakkeEvolution
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.spatialBrakke_extinguished
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.fixed_kernel_lt
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.original
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.tangent
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.original_eq
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.tangent_eq
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.full_zoom
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.unique_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.lemma8c_counterexample
assert_no_sorry lemma8_client

end LeanGeometryTests.ShrinkingCylinder
