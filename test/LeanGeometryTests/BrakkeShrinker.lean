module

import LeanGeometry.MeanCurvatureFlow.Brakke.Shrinker
import Mathlib.Util.AssertNoSorry

/-! Integrability for signed spatial tests on a negative time interval. -/
open LeanGeometry.Ilmanen1995 MeasureTheory Set
open scoped ContDiff InnerProductSpace

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {ν : ℝ → Measure E} {θ : E → ℝ} {P : ℝ → E → SurfacePlane E}
    (h : HasRectifiableShrinkerEvolution W ν θ P) (hw : IsWeakStaticSurfaceShrinker W)
    {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∀ t ∈ Icc a b, Integrable (fun x ↦
      let H := weakShrinkerLiftedMeanCurvature t (x, P t x);
      -φ x * ‖H‖^2 + ⟪H, gradient φ x - (P t x).val (gradient φ x)⟫_ℝ) (ν t) :=
  (h.brakke_equality hw hab hb hφ hc).1

assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.brakke_equality
