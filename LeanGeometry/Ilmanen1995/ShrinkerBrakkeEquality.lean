module

public import LeanGeometry.Ilmanen1995.ShrinkerFirstVariationMeasure
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Positivity

/-! # The positivity domain and projected Brakke identity on negative times -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Restricting a measure to a neighborhood preserves all its small-scale
spatial limits at the center. -/
public theorem vague_spatialRescale_restrict_of_mem_nhds
    {μ V : Measure E} {x : E}
    (h : VagueMeasureTendsto (fun r ↦ parabolicAreaRescale x r μ) (𝓝[>] 0) V)
    {U : Set E} (hu : U ∈ 𝓝 x) :
    VagueMeasureTendsto (fun r ↦ parabolicAreaRescale x r (μ.restrict U)) (𝓝[>] 0) V := by
  intro f hf hc
  obtain ⟨R,hR,hK⟩ := hc.isBounded.subset_ball_lt 0 (0:E)
  obtain ⟨d,hd,hu'⟩ := Metric.mem_nhds_iff.mp hu
  refine (h f hf hc).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hd hR)] with r hr
  rw [integral_parabolicAreaRescale x r μ hf,integral_parabolicAreaRescale x r (μ.restrict U) hf]
  congr 1
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
  apply notMem_support.mp
  intro hne
  have hd' := hK (subset_tsupport _ hne)
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr.1).le,
    inv_mul_lt_iff₀ hr.1] at hd'
  exact hz (hu' (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hd'.trans ((lt_div_iff₀ hR).mp hr.2))))

/-- At every negative time the spatial measure and its first variation
obey the finiteness, absolute continuity and tangent conditions on the
open positivity set used in the convention following (16). -/
public theorem HasRectifiableShrinkerEvolution.positive_test_domain
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ}
    {P : ℝ → E → SurfacePlane E} (h : HasRectifiableShrinkerEvolution W ν θ P)
    {t : ℝ} (ht : t < 0) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    let U := {x | 0 < φ x}
    let μ := (ν t).restrict U
    let H (x : E) := weakShrinkerLiftedMeanCurvature t (x,P t x)
    let δ := μ.withDensityᵥ (fun x ↦ -H x)
    μ.Regular ∧ (∀ᵐ x ∂μ, ∃ b : ℝ, 0 < b ∧ VagueMeasureTendsto
      (fun r ↦ parabolicAreaRescale x r μ) (𝓝[>] 0) (ENNReal.ofReal b • (P t x).area)) ∧
    IsFiniteMeasure δ.variation ∧ δ.variation ≪ μ ∧
    (∀ Y : E → E, ContDiff ℝ 1 Y → tsupport Y ⊆ U →
      δ.Integrable Y ∧ (∫ x, surfaceVarifoldDivergence Y (x,P t x) ∂ν t) =
        ∫ᵛ x, Y x ∂[innerSL ℝ; δ]) ∧
    Integrable (fun x ↦ φ x * ‖H x‖^2) (ν t) := by
  intro U μ H δ
  have hU : IsOpen U := isOpen_lt continuous_const hφ.continuous
  have hsub : U ⊆ tsupport φ := fun _ hx ↦ subset_tsupport _ (show φ _ ≠ 0 from ne_of_gt hx)
  have hk : IsCompact (closure U) := hc.of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_tsupport φ))
  obtain ⟨hν,_,_,htan,hHm,_,hsq,_⟩ := h.2 t ht
  let : (ν t).Regular := hν
  obtain ⟨_,_,hvar⟩ := h.firstVariation_measure ht
  obtain ⟨hH,_,hY⟩ := hvar U hU.measurableSet hk
  have hN : Integrable (fun x ↦ -H x) μ := hH.neg
  have he : δ.variation = μ.withDensity (fun x ↦ ‖H x‖ₑ) := by
    simp only [δ,Measure.variation_withDensityᵥ hN,eNorm_neg]
  refine ⟨inferInstance,?_,⟨?_⟩,?_,hY,?_⟩
  · filter_upwards [ae_restrict_mem hU.measurableSet,ae_restrict_of_ae htan] with x hx ht'
    exact ⟨_,ht'.1,vague_spatialRescale_restrict_of_mem_nhds ht'.2.1 (hU.mem_nhds hx)⟩
  · rw [he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hH.hasFiniteIntegral
  · rw [he]
    exact withDensity_absolutelyContinuous _ _
  · obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hi : IntegrableOn (fun x ↦ φ x * ‖H x‖^2) (tsupport φ) (ν t) := by
      refine ((hsq _ hc).const_mul C).mono' (hφ.continuous.measurable.mul
        (hHm.norm.pow_const 2) |>.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with x hx
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hC x hx) (sq_nonneg _)
    exact hi.integrable_of_forall_notMem_eq_zero (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])

/-- Formula (16) on the actual spatial area, in the literal normal
projection form, including integrability at every time. For this family
there is equality, even for signed compactly supported tests. -/
public theorem HasRectifiableShrinkerEvolution.brakke_equality
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {ν : ℝ → Measure E} {θ : E → ℝ} {P : ℝ → E → SurfacePlane E}
    (h : HasRectifiableShrinkerEvolution W ν θ P) (hw : IsWeakStaticSurfaceShrinker W)
    {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    let H (t : ℝ) (x : E) := weakShrinkerLiftedMeanCurvature t (x,P t x)
    let f (t : ℝ) (x : E) :=
      -φ x * ‖H t x‖^2 + ⟪H t x,gradient φ x - (P t x).val (gradient φ x)⟫_ℝ
    let B (t : ℝ) := ∫ x, f t x ∂ν t
    (∀ t ∈ Icc a b, Integrable (f t) (ν t)) ∧
    ContinuousOn B (Icc a b) ∧ IntervalIntegrable B volume a b ∧
      (∫ x, φ x ∂ν b) = (∫ x, φ x ∂ν a) + ∫ t in a..b, B t := by
  intro H f B
  let R (t : ℝ) (x : E) := fderiv ℝ φ x (H t x) - φ x * ‖H t x‖^2
  have he (t : ℝ) (ht : t < 0) : f t = R t := by
    funext x
    obtain ⟨_,_,_,_,_,hn,_⟩ := h.2 t ht
    obtain ⟨K,_,hK⟩ := (P t x).property
    have heq : K.starProjection (H t x) = 0 := by rw [hK]; exact hn x
    dsimp only [f,R]
    rw [inner_sub_right,← hK,← K.inner_starProjection_left_eq_right,heq,inner_zero_left,sub_zero,
      real_inner_comm,inner_gradient_left,neg_mul,add_comm,sub_eq_add_neg]
  have ht (t : ℝ) (ht : t ∈ Icc a b) := ht.2.trans_lt hb
  have hB : EqOn B (fun t ↦ ∫ x, R t x ∂ν t) (Icc a b) := fun t ht' ↦ by
    dsimp only [B]
    rw [he t (ht t ht')]
  obtain ⟨hr,_,hEq⟩ := h.intervalIntegral_mass hw hab hb hφ hc
  have hc' := hr.congr hB
  refine ⟨fun t ht' ↦ ?_,hc',hc'.intervalIntegrable_of_Icc hab,?_⟩
  · rw [he t (ht t ht')]
    obtain ⟨_,_,_,_,_,_,_,_,hv⟩ := h.2 t (ht t ht')
    exact (hv φ hφ hc).1
  · rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hab] : EqOn B _ (uIcc a b))]
    exact hEq

end LeanGeometry.Ilmanen1995
