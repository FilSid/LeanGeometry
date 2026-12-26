module

public import LeanGeometry.MeanCurvatureFlow.Brakke.SquaredCutoff
public import LeanGeometry.Ilmanen1995.VectorFirstVariation
import Mathlib.Tactic.Ring

/-! # Squared-cutoff area in a smooth flow chart -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-- The derivative for a squared ambient cutoff in a single open chart of
a smooth vector mean curvature flow. The material factor `χ` is independent
of time and has compact support inside the chart. -/
public theorem hasDerivAt_integral_squaredCutoff_chartArea
    {ι X E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : ι → X) {I : Set ℝ} {U : Set X} (hI : IsOpen I) (hU : IsOpen U)
    {t : ℝ} (ht : t ∈ I) {F : ℝ × X → E} (hF : ContDiffOn ℝ 2 F (I ×ˢ U))
    (hFrame : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0, e i)))
    (hFlow : ∀ z ∈ I ×ˢ U, fderiv ℝ F z (1, 0) =
      chartMeanCurvatureVector (fun y ↦ F (z.1, y)) e z.2)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {χ : X → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    let J (t : ℝ) (x : X) := Real.sqrt (Huisken1990.chartMetric F e (t, x)).det
    let H (x : X) := chartMeanCurvatureVector (fun y ↦ F (t, y)) e x
    HasDerivAt (fun s ↦ ∫ x, χ x * (ψ (F (s, x)) ^ 2 * J s x) ∂μ)
      (∫ x, χ x * ((-(ψ (F (t, x)) ^ 2) * ‖H x‖ ^ 2 +
        ⟪(2 * ψ (F (t, x))) • gradient ψ (F (t, x)), H x⟫_ℝ) * J t x) ∂μ) t := by
  intro J H
  let w (z : ℝ × X) := ψ (F z) ^ 2
  have hw : ContDiffOn ℝ 1 w (I ×ˢ U) :=
    (hψ.comp_contDiffOn (hF.of_le (by norm_num))).pow 2
  refine (hasDerivAt_integral_chartArea_of_vector_mcf μ e hI hU ht hF hFrame hFlow hw
    hχ hχc hχU).congr_deriv ?_
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  by_cases h : χ x = 0
  · simp [h]
  have hx : x ∈ U := hχU (subset_tsupport χ h)
  have hz : (t, x) ∈ I ×ˢ U := ⟨ht, hx⟩
  have hFD := (((hF (t, x) hz).contDiffAt ((hI.prod hU).mem_nhds hz)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hψD := ((hψ.contDiffAt (x := F (t, x))).differentiableAt one_ne_zero).hasFDerivAt
  have hwd : fderiv ℝ w (t, x) (1, 0) =
      2 * ψ (F (t, x)) * fderiv ℝ ψ (F (t, x)) (fderiv ℝ F (t, x) (1, 0)) := by
    have hh := DFunLike.congr_fun (((hψD.comp (t, x) hFD).pow 2).fderiv) (1, 0)
    simpa only [w, smul_apply, ContinuousLinearMap.comp_apply,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one, two_nsmul, smul_eq_mul, two_mul, Function.comp_apply] using hh
  have hV : fderiv ℝ F (t, x) (1, 0) = H x := hFlow _ hz
  change χ x * ((fderiv ℝ w (t, x) (1, 0) - w (t, x) * ‖H x‖ ^ 2) * J t x) = _
  rw [hwd, hV, ← inner_gradient_left]
  simp only [w, real_inner_smul_left]
  ring

end LeanGeometry.Ilmanen1995
