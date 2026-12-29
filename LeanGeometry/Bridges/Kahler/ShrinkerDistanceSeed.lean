/-
Copyright (c) 2026 The DifferentialGeometry contributors.
Adapted from differential-geometry v1.0.0 by Yuan Liao, Ziyang Qin, Jui-Hui Chung,
Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu,
Bennett Chow, and contributors, as credited in its CITATION.cff.
Revision 260d78bde1734eea2c25ed8b015c254d680f481f.
https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f
Original source:
  DifferentialGeometry/Geometry/Metric/RicciSoliton/ScalarLowerBound.lean
  (exists_local_soliton_control), with the pointwise estimate there from
  DifferentialGeometry/Geometry/Comparison/BonnetMyers/RicciPointwise.lean.
Released under the Apache License 2.0. See external/differential-geometry/LICENSE
and external/differential-geometry/NOTICE for the original license and attribution.
Modifications: bound the Ricci tensor directly using the maintained quadratic-form
estimate, work on arbitrary compact sets, and allow arbitrary closed-ball radii.
-/
module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

/-! # Local Ricci and gradient bounds for distance comparison -/

public section

namespace LeanGeometry.Kahler

open Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- On a compact set the Ricci quadratic form and the gradient of a smooth function
are uniformly bounded in the metric. -/
theorem exists_ricci_and_gradient_bounds_on_isCompact
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {K : Set M} (hK : IsCompact K) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      (∀ y ∈ K, ∀ v : TangentSpace I y, |ricciTensor g y v v| ≤ C * g.inner y v v) ∧
      (∀ y ∈ K, Real.sqrt (normGradSqFun g f y) ≤ B) := by
  let R : M → ℝ := fun y =>
    (Module.finrank ℝ E : ℝ) * Real.sqrt (normSq0S g y 2 (metricRicci g y))
  let G : M → ℝ := fun y => Real.sqrt (normGradSqFun g f y)
  have hR : Continuous R :=
    continuous_const.mul (Real.continuous_sqrt.comp (normSq0S_cont g (metricRicci g)))
  have hG : Continuous G := Real.continuous_sqrt.comp (normGradSqFun_continuous g hf)
  obtain ⟨C, hC⟩ := (hK.image hR).bddAbove
  obtain ⟨B, hB⟩ := (hK.image hG).bddAbove
  refine ⟨max C 0, max B 0, le_max_right .., le_max_right .., ?_, ?_⟩
  · intro y hy v
    have hquad := tensor02_quadForm_abs_le_normSq g (metricRicciAt g y) v
    rw [metricRicciAt_apply_eq_ricciTensor g y v v] at hquad
    change |ricciTensor g y v v| ≤ R y * g.inner y v v at hquad
    exact hquad.trans (mul_le_mul_of_nonneg_right
      ((hC (mem_image_of_mem R hy)).trans (le_max_left C 0))
      (metric_inner_self_nonneg g y v))
  · intro y hy
    exact (hB (mem_image_of_mem G hy)).trans (le_max_left B 0)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- A closed ball in a complete Riemannian manifold admits a Ricci lower bound in
the Bishop comparison normalization and a uniform gradient bound. -/
theorem exists_ricci_and_gradient_bounds_on_closedEBall
    [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hcomplete : RiemannianMetricComplete g) (O : M) (R : ℝ) :
    ∃ q B : ℝ, 0 ≤ q ∧ 0 ≤ B ∧
      (0 < Module.finrank ℝ E - 1 →
        ∀ y : M, riemannianEDistOf g O y ≤ ENNReal.ofReal R →
          ∀ v : TangentSpace I y,
            -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
              ricciTensor g y v v) ∧
      (∀ y : M, riemannianEDistOf g O y ≤ ENNReal.ofReal R →
        Real.sqrt (normGradSqFun g f y) ≤ B) := by
  obtain ⟨C, B, hC, hB, hRic, hgrad⟩ :=
    exists_ricci_and_gradient_bounds_on_isCompact g f.contMDiff
      (hcomplete.closedEBall_isCompact O R)
  refine ⟨Real.sqrt C, B, Real.sqrt_nonneg C, hB, ?_, hgrad⟩
  intro hd y hy v
  have hd' : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hcoef : C ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (Real.sqrt C) ^ 2 := by
    rw [Real.sq_sqrt hC]
    exact le_mul_of_one_le_left hC hd'
  have hmul := mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g y v)
  rw [neg_mul]
  exact (neg_le_neg hmul).trans (abs_le.mp (hRic y hy v)).1

end LeanGeometry.Kahler
