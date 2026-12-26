module

import LeanGeometry.MeanCurvatureFlow.Brakke
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Util.AssertNoSorry

/-! Local tests, curvature signs and both directions of a jump, without importing PaperLib. -/

open LeanGeometry.MeanCurvatureFlow MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E} {I : Set ℝ} {μ : ℝ → Measure E}

-- All three terms contribute, even for affine functions. The spatial term
-- changes sign with the curvature, while the dissipation is quadratic.
example (v t x : ℝ) :
    Brakke.integrand (fun _ _ ↦ v) (fun p ↦ p.1 + p.2) t x =
      -v ^ 2 * (x + t) + v + 1 := by
  simp [Brakke.integrand, Real.norm_eq_abs, sq_abs, fderiv_add_const, deriv_const_add_id]

-- No condition on f outside U. Zero curvature allows loss of mass, so the
-- conclusion is monotonicity even if both endpoints are exceptional times.
private theorem zero_curvature_mono {V : ℝ → Measure (E × OpenGA.Grassmannian E m)}
    (h : Brakke.WithCurvature m U I μ V (fun _ ↦ 0)) {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I)
    {f : E → ℝ} (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x ∧ 0 ≤ f x)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (hs : ∀ x ∈ U, x ∉ K → f x = 0) :
    (∫ x, f x ∂μ b) ≤ ∫ x, f x ∂μ a := by
  let φ (p : E × ℝ) := f p.1
  have hp : Brakke.IsTestOn U a b φ := by
    refine ⟨fun p hU ↦ ?_, K, hK, hKU, fun _ _ ↦ hs⟩
    exact ⟨(hf p.1 hU.1).1.comp p contDiffAt_fst, (hf p.1 hU.1).2⟩
  have hφ : Brakke.SatisfiesInequality μ (fun _ ↦ 0) a b φ := h.test a b hab hi φ hp
  simpa [Brakke.integrand, φ, sub_nonpos] using hφ.2.2.2.2

assert_no_sorry zero_curvature_mono

example (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1) (x : E) (a : ℝ) :
    Brakke.IsIntegralBrakkeFlowOn m (Metric.ball x 1) (Icc a a) (fun _ ↦ 0) :=
  Brakke.zero_flow hm hd Metric.isOpen_ball ordConnected_Icc

example (h : Brakke.IsIntegralBrakkeFlowOn m U I μ) {a b : ℝ} (hi : Icc a b ⊆ I) :
    Brakke.IsIntegralBrakkeFlowOn m U (Icc a b) ((Iio b).indicator μ) ∧
      (Iio b).indicator μ b = 0 :=
  ⟨(h.mono ordConnected_Icc hi).drop b, by simp⟩

example {a b : ℝ} (hab : a < b) (hi : Icc a b ⊆ I) (hz : ∀ t ∈ Ico a b, μ t = 0)
    {φ : E × ℝ → ℝ} (hp : Brakke.IsTestOn U a b φ) (hb : 0 < ∫ x, φ (x, b) ∂μ b) :
    ¬ Brakke.IsIntegralBrakkeFlowOn m U I μ :=
  fun h ↦ hb.not_ge (h.no_creation hab hi hz hp)

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.empty_slice_integral
assert_no_sorry LeanGeometry.GMT.Varifold.IsIntegralOn.rectifiable
assert_no_sorry LeanGeometry.GMT.Varifold.isIntegralOn_zero
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature.finite
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature.mass_energy_lt_top
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.zero_flow
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.mono
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.drop
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.no_creation

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsTestOn
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.SatisfiesInequality
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature
assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.integrand
