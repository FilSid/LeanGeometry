module

public import LeanGeometry.Ilmanen1995.ParabolicShrinkerDefect
public import LeanGeometry.Ilmanen1995.GaussianExhaustion
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of parabolic defect energy with the original Gaussian drop -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ENNReal Topology
open Huisken1990 (backwardGaussian)

variable {M E : Type*} [NormedAddCommGroup E]

/-- The squared defect of the zoom, in material coordinates and at the
corresponding original time. The chart verification uses the full vector
mean curvature and the normal part of the recentered position. -/
@[expose] public noncomputable def parabolicMaterialSquaredDefect (s scale : ℝ)
    (δ : ℝ × M → ℝ) (z : ℝ × M) : ℝ :=
  scale ^ 2 * δ (s + scale ^ 2 * z.1, z.2)

/-- Verification that the transported defect is the actual squared
shrinker residual in each rescaled spatial chart. -/
public theorem parabolicMaterialSquaredDefect_eq_chart
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (y : E) (s : ℝ) {scale : ℝ} (hScale : 0 < scale) (t : ℝ)
    (F : ℝ × M → E) (δ : ℝ × M → ℝ) (p : ℝ × ℝ → M) (e : Fin 2 → ℝ × ℝ)
    (z : ℝ × ℝ)
    (hImm : LinearIndependent ℝ (fun i ↦
      fderiv ℝ (fun w ↦ F (s + scale ^ 2*t,p w)) z (e i)))
    (hδ : δ (s + scale ^ 2*t,p z) =
      ‖chartShrinkerResidual (s - (s + scale ^ 2*t))
        (fun w ↦ F (s + scale ^ 2*t,p w)) e y z‖ ^ 2) :
    parabolicMaterialSquaredDefect s scale δ (t,p z) =
      ‖chartShrinkerResidual (-t) (fun w ↦ parabolicMaterialPosition y s scale F (t,p w)) e 0 z‖ ^ 2 := by
  let G (q : ℝ × (ℝ × ℝ)) := F (q.1,p q.2)
  change scale ^ 2 * δ (s + scale ^ 2 * t,p z) =
    ‖chartShrinkerResidual (-t) (fun w ↦ parabolicMaterialPosition y s scale G (t,w)) e 0 z‖ ^ 2
  rw [chartShrinkerResidual_parabolicMaterialPosition y s hScale t G e z hImm,
    norm_smul, Real.norm_eq_abs, abs_of_pos hScale, mul_pow, hδ]

variable [MeasurableSpace M]

/-- The moving material area of the zoom. If the input area is induced by
the chart Gram density, so is the output area. -/
@[expose] public noncomputable def parabolicMaterialMeasure (s scale : ℝ)
    (μ : ℝ → Measure M) (t : ℝ) : Measure M :=
  ENNReal.ofReal (scale⁻¹ ^ 2) • μ (s + scale ^ 2 * t)

/-- The time-specific material chart measure under the zoom is the actual
Gram area pushforward, retaining all material sheets. -/
public theorem parabolicMaterialMeasure_restrict_gramArea [InnerProductSpace ℝ E]
    (y : E) (s scale t : ℝ) (F : ℝ × M → E) (μ : ℝ → Measure M)
    (U : Set M) (V : Set (ℝ × ℝ)) (p : ℝ × ℝ → M) (hp : Measurable p)
    (hμ : (μ (s + scale ^ 2*t)).restrict U =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s + scale ^ 2*t,p z)) V)).map p) :
    (parabolicMaterialMeasure s scale μ t).restrict U =
      (volume.withDensity (coareaAreaDensity
        (fun z ↦ parabolicMaterialPosition y s scale F (t,p z)) V)).map p :=
  restrict_parabolicMaterialPosition_gramArea y s scale t F μ U V p hp hμ

/-- Gaussian weighted material dissipation, at the pole `(y,s)`.
Only the evaluations strictly before the pole are used in the estimates. -/
@[expose] public noncomputable def gaussianMaterialDefectOn (y : E) (s : ℝ)
    (F : ℝ × M → E) (μ : ℝ → Measure M) (δ : ℝ × M → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioc a b, ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 s (F (u,x) - y) u * δ (u,x)) ∂(μ u)

/-- The unweighted scaled defect over the actual inverse image of the
open spatial ball, with the rescaled material area at every time. -/
@[expose] public noncomputable def parabolicDefectBallEnergy [InnerProductSpace ℝ E]
    (y : E) (s scale : ℝ) (F : ℝ × M → E) (μ : ℝ → Measure M)
    (δ : ℝ × M → ℝ) (a b R : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc a b, ∫⁻ x in {x | parabolicMaterialPosition y s scale F (t,x) ∈ Metric.ball 0 R},
    ENNReal.ofReal (parabolicMaterialSquaredDefect s scale δ (t,x)) ∂(parabolicMaterialMeasure s scale μ t)

omit [MeasurableSpace M] in
/-- The inverse image of a ball of radius `R` at zoom time `t` is the
original inverse image of the ball of radius `scale * R` at its own time. -/
public theorem preimage_ball_parabolicMaterialPosition [InnerProductSpace ℝ E]
    (y : E) (s : ℝ) {scale : ℝ} (hScale : 0 < scale) (t R : ℝ) (F : ℝ × M → E) :
    (fun x ↦ parabolicMaterialPosition y s scale F (t,x)) ⁻¹' Metric.ball 0 R =
      (fun x ↦ F (s + scale ^ 2*t,x)) ⁻¹' Metric.ball y (scale * R) := by
  ext x
  change dist (scale⁻¹ • (F (s + scale ^ 2*t,x) - y)) 0 < R ↔
    dist (F (s + scale ^ 2*t,x)) y < scale * R
  rw [dist_zero_right, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hScale),
    ← div_eq_inv_mul, div_lt_iff₀ hScale, mul_comm R scale]

private theorem lintegral_affine_time {s scale a b : ℝ} (hScale : 0 < scale)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal (scale ^ 2) * f (s + scale ^ 2 * t)) =
      ∫⁻ u in Ioc (s + scale ^ 2*a) (s + scale ^ 2*b), f u := by
  let g (t : ℝ) := s + scale ^ 2 * t
  have hg (t : ℝ) : HasDerivAt g (scale ^ 2) t := by
    simpa only [g, id_eq, mul_one] using ((hasDerivAt_id t).const_mul (scale ^ 2)).const_add s
  have hinc : StrictMono g := fun x z hx ↦
    add_lt_add_right (mul_lt_mul_of_pos_left hx (sq_pos_of_pos hScale)) _
  have hImage : g '' Ioc a b = Ioc (s + scale ^ 2*a) (s + scale ^ 2*b) := by
    simpa only [g, add_comm s] using image_affine_Ioc (sq_pos_of_pos hScale) s a b
  exact (by
    rw [← hImage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
      (fun t _ ↦ (hg t).hasDerivWithinAt) hinc.injective.injOn, abs_of_nonneg (sq_nonneg scale)])

/-- The full Gaussian defect integral is exactly invariant under the
space-time zoom. This identity includes the affine Jacobian of time, the
spatial dimension-two area change, and the true heat kernel scaling. -/
public theorem gaussianMaterialDefectOn_parabolic [InnerProductSpace ℝ E]
    (y : E) (s : ℝ) {scale : ℝ} (hScale : 0 < scale) {a b : ℝ} (hb : b < 0)
    (F : ℝ × M → E) (μ : ℝ → Measure M) (δ : ℝ × M → ℝ) :
    gaussianMaterialDefectOn 0 0 (parabolicMaterialPosition y s scale F)
      (parabolicMaterialMeasure s scale μ) (parabolicMaterialSquaredDefect s scale δ) a b =
    gaussianMaterialDefectOn y s F μ δ (s + scale ^ 2*a) (s + scale ^ 2*b) := by
  let f (u : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 s (F (u,x) - y) u * δ (u,x)) ∂(μ u)
  calc
    _ = ∫⁻ t in Ioc a b, ENNReal.ofReal (scale ^ 2) * f (s + scale ^ 2*t) := by
      unfold gaussianMaterialDefectOn
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      let u := s + scale ^ 2 * t
      let w (x : M) := ENNReal.ofReal (backwardGaussian 2 s (F (u,x) - y) u * δ (u,x))
      have hW (x : M) :
          ENNReal.ofReal (backwardGaussian 2 0 (parabolicMaterialPosition y s scale F (t,x) - 0) t *
            parabolicMaterialSquaredDefect s scale δ (t,x)) =
            ENNReal.ofReal (scale ^ 2) * (ENNReal.ofReal (scale ^ 2) * w x) := by
        rw [sub_zero]
        change ENNReal.ofReal (backwardGaussian 2 0 (scale⁻¹ • (F (u,x) - y)) t *
          (scale ^ 2 * δ (u,x))) = _
        rw [backwardGaussian_two_parabolic_time s hScale t (ht.2.trans_lt hb)]
        rw [← ENNReal.ofReal_mul (sq_nonneg scale), ← ENNReal.ofReal_mul (sq_nonneg scale)]
        congr 1
        simp only [u]
        ring
      simp only [hW, parabolicMaterialMeasure, lintegral_smul_measure, smul_eq_mul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hCancel : ENNReal.ofReal (scale⁻¹ ^ 2) * ENNReal.ofReal (scale ^ 2) = 1 := by
        rw [← ENNReal.ofReal_mul (sq_nonneg scale⁻¹), ← mul_pow,
          inv_mul_cancel₀ hScale.ne', one_pow, ENNReal.ofReal_one]
      change ENNReal.ofReal (scale⁻¹ ^ 2) *
        (ENNReal.ofReal (scale ^ 2) * (ENNReal.ofReal (scale ^ 2) * f u)) = _
      rw [← mul_assoc (ENNReal.ofReal (scale⁻¹ ^ 2)) (ENNReal.ofReal (scale ^ 2)), hCancel, one_mul]
    _ = _ := lintegral_affine_time hScale f

/-- The cutoff ball integral over the closed time window agrees with
the half-open version. Its endpoint slices do not affect time integration. -/
public theorem parabolicDefectBallEnergy_eq_Icc [InnerProductSpace ℝ E]
    (y : E) (s scale : ℝ) (F : ℝ × M → E) (μ : ℝ → Measure M)
    (δ : ℝ × M → ℝ) (a b R : ℝ) :
    parabolicDefectBallEnergy y s scale F μ δ a b R =
      ∫⁻ t in Icc a b, ∫⁻ x in {x | parabolicMaterialPosition y s scale F (t,x) ∈ Metric.ball 0 R},
        ENNReal.ofReal (parabolicMaterialSquaredDefect s scale δ (t,x))
          ∂(parabolicMaterialMeasure s scale μ t) := by
  unfold parabolicDefectBallEnergy
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- On every strictly negative time window, the unweighted local defect
energy is bounded by the original Gaussian dissipation of its actual
preterminal window, with a constant depending only on the zoomed window
and the spatial radius. -/
public theorem parabolicDefectBallEnergy_le_gaussian [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (y : E) (s : ℝ) {scale : ℝ} (hScale : 0 < scale) {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    (R : ℝ) (F : ℝ × M → E) (hF : Measurable F) (μ : ℝ → Measure M)
    (δ : ℝ × M → ℝ) (hδ : ∀ z, 0 ≤ δ z) :
    parabolicDefectBallEnergy y s scale F μ δ a b R ≤
      ENNReal.ofReal ((backwardGaussianTwoLower a b R)⁻¹) *
        gaussianMaterialDefectOn y s F μ δ (s + scale ^ 2*a) (s + scale ^ 2*b) := by
  let K := backwardGaussianTwoLower a b R
  let C := ENNReal.ofReal (K⁻¹)
  have hK : 0 < K := backwardGaussianTwoLower_pos (hab.trans_lt hb) R
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  let G := parabolicMaterialPosition y s scale F
  let ν := parabolicMaterialMeasure s scale μ
  let ζ := parabolicMaterialSquaredDefect s scale δ
  rw [← gaussianMaterialDefectOn_parabolic y s hScale hb F μ δ]
  change (∫⁻ t in Ioc a b, ∫⁻ x in {x | G (t,x) ∈ Metric.ball 0 R},
      ENNReal.ofReal (ζ (t,x)) ∂(ν t)) ≤ C * gaussianMaterialDefectOn 0 0 G ν ζ a b
  unfold gaussianMaterialDefectOn
  rw [← lintegral_const_mul' _ _ hC]
  refine setLIntegral_mono' measurableSet_Ioc (fun t ht ↦ ?_)
  let U := {x | G (t,x) ∈ Metric.ball 0 R}
  have hFt : Measurable (fun x ↦ F (s + scale ^ 2*t,x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable (fun x ↦ G (t,x)) := by
    change Measurable (scale⁻¹ • (fun x ↦ F (s + scale ^ 2*t,x) - y))
    exact (hFt.sub_const y).const_smul scale⁻¹
  have hU : MeasurableSet U := hG Metric.isOpen_ball.measurableSet
  calc
    _ ≤ ∫⁻ x in U, C * ENNReal.ofReal (backwardGaussian 2 0 (G (t,x) - 0) t * ζ (t,x)) ∂(ν t) := by
      refine setLIntegral_mono' hU (fun x hx ↦ ?_)
      have hn : ‖G (t,x)‖ ≤ R := (by
        simpa only [U, mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using hx : ‖G (t,x)‖ < R).le
      have hLower := backwardGaussianTwoLower_le hb (Ioc_subset_Icc_self ht) hn
      have hNonneg : 0 ≤ ζ (t,x) := mul_nonneg (sq_nonneg _) (hδ _)
      rw [sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)]
      apply ENNReal.ofReal_le_ofReal
      have hA := mul_le_mul_of_nonneg_left hLower (inv_nonneg.mpr hK.le)
      rw [inv_mul_cancel₀ hK.ne'] at hA
      rw [← mul_assoc]
      exact (one_mul (ζ (t,x))).symm.trans_le (mul_le_mul_of_nonneg_right hA hNonneg)
    _ ≤ ∫⁻ x, C * ENNReal.ofReal (backwardGaussian 2 0 (G (t,x) - 0) t * ζ (t,x)) ∂(ν t) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_const_mul' _ _ hC

/-- Whenever the actual Gaussian defect dissipated in shrinking original
time windows tends to zero, every corresponding rescaled compact negative
cylinder has vanishing unweighted material defect energy. -/
public theorem tendsto_parabolicDefectBallEnergy_of_gaussian_tail [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι}
    (y : E) (s : ℝ) {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    (R : ℝ) (F : ℝ × M → E) (hF : Measurable F) (μ : ℝ → Measure M)
    (δ : ℝ × M → ℝ) (hδ : ∀ z, 0 ≤ δ z) (scale : ι → ℝ) (hScale : ∀ i, 0 < scale i)
    (hTail : Tendsto (fun i ↦ gaussianMaterialDefectOn y s F μ δ
      (s + (scale i)^2*a) (s + (scale i)^2*b)) l (𝓝 0)) :
    Tendsto (fun i ↦ parabolicDefectBallEnergy y s (scale i) F μ δ a b R) l (𝓝 0) := by
  let C := ENNReal.ofReal ((backwardGaussianTwoLower a b R)⁻¹)
  have hBound : Tendsto (fun i ↦ C * gaussianMaterialDefectOn y s F μ δ
      (s + (scale i)^2*a) (s + (scale i)^2*b)) l (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.mul (tendsto_const_nhds (x := C)) (Or.inr ENNReal.zero_ne_top)
        hTail (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    (fun _ ↦ zero_le) (fun i ↦ parabolicDefectBallEnergy_le_gaussian y s (hScale i) hab hb R F hF μ δ hδ)

end LeanGeometry.Ilmanen1995
