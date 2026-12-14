module

public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-! # The local variation measure of a proper immersed material slice -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "Model" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The local first variation is the ambient pushforward of the actual
negative material mean curvature, integrated against material area over
the preimage of the chosen neighborhood. On relatively compact Borel
sets the density is integrable by properness. -/
@[expose] public noncomputable def localFirstVariation
    (S : ProperImmersedSurfaceSlice M E) (U : Set E) : VectorMeasure E E :=
  ((S.area.restrict (S.position ⁻¹' U)).withDensityᵥ (fun x ↦ -S.meanCurvature x)).map S.position

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
private theorem integrableOn_preimage_of_isCompact_closure
    (S : ProperImmersedSurfaceSlice M E) {U : Set E} (hU : IsCompact (closure U))
    {A : Type*} [NormedAddCommGroup A] {f : M → A} (hf : Continuous f) :
    IntegrableOn f (S.position ⁻¹' U) S.area := by
  let _ := S.area_compact_finite
  have hk := S.proper.isCompact_preimage hU
  have hm : MeasurableSet (S.position ⁻¹' closure U) :=
    (isClosed_closure.preimage S.proper.continuous).measurableSet
  exact (hf.continuousOn.integrableOn_compact' hk hm).mono_set (preimage_mono subset_closure)

/-- The local vector measure on an ambient Borel set is the negative
integral of the true material mean curvature over its preimage, with
the ambient localization retained. -/
public theorem localFirstVariation_apply
    (S : ProperImmersedSurfaceSlice M E) {U A : Set E}
    (hU : MeasurableSet U) (hUc : IsCompact (closure U)) (hA : MeasurableSet A) :
    S.localFirstVariation U A = -(∫ x in S.position ⁻¹' (U ∩ A), S.meanCurvature x ∂S.area) := by
  have hm := S.proper.continuous.measurable
  have hH : IntegrableOn (fun x ↦ -S.meanCurvature x) (S.position ⁻¹' U) S.area :=
    integrableOn_preimage_of_isCompact_closure S hUc S.continuous_meanCurvature.neg
  rw [localFirstVariation, VectorMeasure.map_apply _ hm hA, withDensityᵥ_apply hH (hm hA),
    integral_neg, Measure.restrict_restrict' (hm hU), ← preimage_inter, inter_comm A U]

/-- The total variation of the localized measure is carried by its
localizing set. Evaluating on that set gives its full total variation. -/
public theorem localFirstVariation_variation_apply_eq_univ
    (S : ProperImmersedSurfaceSlice M E) {U : Set E} (hU : MeasurableSet U)
    (hUc : IsCompact (closure U)) :
    (S.localFirstVariation U).variation U = (S.localFirstVariation U).variation univ := by
  have h0 : (S.localFirstVariation U).variation Uᶜ = 0 := by
    apply (VectorMeasure.variation_apply_eq_zero hU.compl).mpr
    intro A hAU hA
    have hEmpty : U ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp
      (disjoint_left.mpr (fun _ hy hyA ↦ hAU hyA hy))
    rw [S.localFirstVariation_apply hU hUc hA, hEmpty, preimage_empty, setIntegral_empty, neg_zero]
  rw [← measure_add_measure_compl hU,h0,add_zero]

omit [BorelSpace E] in
/-- Total variation of the local vector measure is dominated by the
pushforward of the actual material curvature norm. The pushforward allows
different material curvature contributions at the same ambient point. -/
public theorem localFirstVariation_variation_le
    (S : ProperImmersedSurfaceSlice M E) {U : Set E} (hU : IsCompact (closure U)) :
    (S.localFirstVariation U).variation ≤
      ((S.area.restrict (S.position ⁻¹' U)).withDensity (fun x ↦ ‖S.meanCurvature x‖ₑ)).map S.position := by
  have hH : IntegrableOn (fun x ↦ -S.meanCurvature x) (S.position ⁻¹' U) S.area :=
    integrableOn_preimage_of_isCompact_closure S hU S.continuous_meanCurvature.neg
  simpa only [localFirstVariation, Measure.variation_withDensityᵥ hH, eNorm_neg] using
    (VectorMeasure.variation_map_le (μ := (S.area.restrict (S.position ⁻¹' U)).withDensityᵥ
      (fun x ↦ -S.meanCurvature x)) (φ := S.position))

/-- On any relatively compact ambient Borel set, the actual local first
variation has finite total variation with the Cauchy–Schwarz bound from
the material curvature energy and ambient mass. -/
public theorem localFirstVariation_variation_le_sqrt_massEnergy
    (S : ProperImmersedSurfaceSlice M E) {U : Set E} (hU : MeasurableSet U)
    (hUc : IsCompact (closure U)) :
    (S.localFirstVariation U).variation univ ≤
      ENNReal.ofReal (Real.sqrt (∫ x in S.position ⁻¹' U, ‖S.meanCurvature x‖ ^ 2 ∂S.area) *
        Real.sqrt ((surfaceVarifoldMass S.varifold).real U)) := by
  let η := S.area.restrict (S.position ⁻¹' U)
  have hm := S.proper.continuous.measurable
  have hH : Integrable S.meanCurvature η :=
    integrableOn_preimage_of_isCompact_closure S hUc S.continuous_meanCurvature
  have hSq : Integrable (fun x ↦ ‖S.meanCurvature x‖ ^ 2) η :=
    integrableOn_preimage_of_isCompact_closure S hUc (S.continuous_meanCurvature.norm.pow 2)
  have hConst : Integrable (fun _ : M ↦ (1 : ℝ)) η :=
    integrableOn_preimage_of_isCompact_closure S hUc continuous_const
  have hH₂ : MemLp S.meanCurvature 2 η :=
    (memLp_two_iff_integrable_sq_norm S.continuous_meanCurvature.aestronglyMeasurable).2 hSq
  have h1₂ : MemLp (fun _ : M ↦ (1 : ℝ)) 2 η :=
    (memLp_two_iff_integrable_sq_norm continuous_const.aestronglyMeasurable).2 (by simpa using hConst)
  have hHolder : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hCS := integral_mul_norm_le_Lp_mul_Lq (f := fun x ↦ ‖S.meanCurvature x‖)
    (g := fun _ : M ↦ (1 : ℝ)) hHolder (by simpa using hH₂.norm) (by simpa using h1₂)
  have hCS' : (∫ x, ‖S.meanCurvature x‖ ∂η) ≤
      Real.sqrt (∫ x, ‖S.meanCurvature x‖ ^ 2 ∂η) * Real.sqrt (η.real univ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_one, mul_one,
      Real.rpow_two, one_pow, integral_const, smul_eq_mul,
      Real.sqrt_eq_rpow] using hCS
  have hMass : η.real univ = (surfaceVarifoldMass S.varifold).real U := by
    rw [S.surfaceVarifoldMass_eq]
    simp only [Measure.real, η, Measure.restrict_apply_univ, Measure.map_apply hm hU]
  refine (S.localFirstVariation_variation_le hUc univ).trans ?_
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x, ‖S.meanCurvature x‖ₑ ∂η) ≤ _
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hH.norm (Eventually.of_forall (fun _ ↦ norm_nonneg _))]
  rw [← hMass]
  exact ENNReal.ofReal_le_ofReal hCS'

omit [MeasurableSpace E] [BorelSpace E] in
private theorem isCompact_closure_ball_zero (R : ℝ) :
    IsCompact (closure (Metric.ball (0 : E) R)) :=
  (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)

/-- The variation bound in the open origin-centered ball used by the
normalized slice estimates, with the actual varifold mass. -/
public theorem localFirstVariation_variation_ball_le_sqrt_massEnergy
    (S : ProperImmersedSurfaceSlice M E) (R : ℝ) :
    (S.localFirstVariation (Metric.ball 0 R)).variation univ ≤
      ENNReal.ofReal (Real.sqrt (S.meanCurvatureEnergy R) *
        Real.sqrt ((surfaceVarifoldMass S.varifold).real (Metric.ball 0 R))) :=
  S.localFirstVariation_variation_le_sqrt_massEnergy Metric.isOpen_ball.measurableSet
    (isCompact_closure_ball_zero R)

/-- A local mass bound and a bound on the actual shrinker-defect energy
give a uniform bound for the local total variation of normalized slices. -/
public theorem localFirstVariation_variation_ball_le_of_mass_defect_bounds
    (S : ProperImmersedSurfaceSlice M E) (τ R : ℝ) {A D : ℝ}
    (hMass : (surfaceVarifoldMass S.varifold).real (Metric.ball 0 R) ≤ A)
    (hDefect : S.defectEnergy τ R ≤ D) :
    (S.localFirstVariation (Metric.ball 0 R)).variation univ ≤
      ENNReal.ofReal (Real.sqrt (2 * D + (2 * τ)⁻¹ ^ 2 * (2 * R ^ 2) * A) * Real.sqrt A) := by
  have hMass' : S.area.real (S.preimageBall R) ≤ A := by
    rw [surfaceVarifoldMass_eq, Measure.real,
      Measure.map_apply S.proper.continuous.measurable Metric.isOpen_ball.measurableSet] at hMass
    exact hMass
  have hH : S.meanCurvatureEnergy R ≤ 2 * D + (2 * τ)⁻¹ ^ 2 * (2 * R ^ 2) * A :=
    (S.meanCurvatureEnergy_le_defectEnergy τ R).trans (by gcongr)
  exact (S.localFirstVariation_variation_ball_le_sqrt_massEnergy R).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul (Real.sqrt_le_sqrt hH) (Real.sqrt_le_sqrt hMass)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))


omit [TopologicalSpace M] [ChartedSpace Plane M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
set_option maxHeartbeats 1200000 in
private theorem inner_integral_withDensity_vector
    (μ : Measure M) {H Y : M → E} (hH : Integrable H μ)
    (hY : Integrable Y (μ.withDensityᵥ H).variation) :
    (∫ᵛ x, Y x ∂[innerSL ℝ; μ.withDensityᵥ H]) = ∫ x, ⟪Y x,H x⟫_ℝ ∂μ := by
  let ν := μ.withDensityᵥ H
  let ρ (x : M) := ‖H x‖ₑ
  let W (x : M) := ‖H x‖⁻¹ • H x
  have hVar : ν.variation = μ.withDensity ρ := Measure.variation_withDensityᵥ hH
  have hWm : AEStronglyMeasurable W ν.variation := by
    rw [hVar]
    apply AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
    exact hH.aestronglyMeasurable.norm.inv₀.smul hH.aestronglyMeasurable
  have hW (x : M) : ‖W x‖ ≤ 1 := by
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_le_one
  have hBack (x : M) (c : E) :
      (ρ x).toReal • ⟪c, W x⟫_ℝ = ⟪c, H x⟫_ℝ := by
    simp only [ρ, toReal_eNorm, W, real_inner_smul_right, smul_eq_mul, ← mul_assoc]
    by_cases hx : H x = 0
    · simp [hx]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
  have hConv (f : M → E) :
      (∫ x, ⟪f x,W x⟫_ℝ ∂ν.variation) = ∫ x, ⟪f x,H x⟫_ℝ ∂μ := by
    rw [hVar, integral_withDensity_eq_integral_toReal_smul₀ hH.aestronglyMeasurable.eNorm
      (Eventually.of_forall fun x ↦ eNorm_lt_top) (fun x ↦ ⟪f x,W x⟫_ℝ)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ hBack x (f x))
  have hPair {f : M → E} (hf : Integrable f ν.variation) :
      Integrable (fun x ↦ ⟪f x,W x⟫_ℝ) ν.variation := by
    apply hf.norm.mono' (hf.aestronglyMeasurable.inner hWm)
    filter_upwards with x
    exact (abs_real_inner_le_norm (f x) (W x)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hW x) (norm_nonneg (f x)))
  calc
    _ = ∫ x, ⟪Y x,W x⟫_ℝ ∂ν.variation := by
      refine Integrable.induction (P := fun f ↦
        (∫ᵛ x, f x ∂[innerSL ℝ; ν]) = ∫ x, ⟪f x,W x⟫_ℝ ∂ν.variation) ?_ ?_ ?_ ?_ hY
      · intro c s hs hsf
        let _ : IsFiniteMeasure (ν.variation.restrict s) := ⟨by simpa using hsf⟩
        rw [VectorMeasure.integral_indicator_const c hs,
          show ν s = ∫ x in s, H x ∂μ from withDensityᵥ_apply hH hs]
        have hInd (x : M) : ⟪s.indicator (fun _ ↦ c) x,W x⟫_ℝ =
            s.indicator (fun x ↦ ⟪c,W x⟫_ℝ) x := by
          by_cases hx : x ∈ s <;> simp [hx]
        simp_rw [hInd]
        rw [integral_indicator hs, hVar,
          setIntegral_withDensity_eq_setIntegral_toReal_smul₀
            hH.aestronglyMeasurable.eNorm.restrict
            (Eventually.of_forall fun x ↦ eNorm_lt_top) (fun x ↦ ⟪c,W x⟫_ℝ) hs]
        rw [(innerSL ℝ c).integral_comp_comm hH.integrableOn |>.symm]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ (hBack x c).symm)
      · intro f g _ hf hg hfE hgE
        rw [VectorMeasure.integral_add hf hg, hfE, hgE]
        simpa only [Pi.add_apply, inner_add_left] using (integral_add (hPair hf) (hPair hg)).symm
      · apply isClosed_eq VectorMeasure.continuous_integral
        have hLip : LipschitzWith 1
            (fun f : M →₁[ν.variation] E ↦ ∫ x, ⟪f x,W x⟫_ℝ ∂ν.variation) := by
          rw [lipschitzWith_iff_norm_sub_le]
          intro f g
          have hf := L1.integrable_coeFn f
          have hg := L1.integrable_coeFn g
          rw [NNReal.coe_one, one_mul, ← integral_sub (hPair hf) (hPair hg)]
          calc
            _ ≤ ∫ x, ‖f x - g x‖ ∂ν.variation := by
              apply norm_integral_le_of_norm_le (hf.sub hg).norm
              filter_upwards with x
              rw [← inner_sub_left]
              exact (abs_real_inner_le_norm (f x - g x) (W x)).trans
                (by simpa only [Pi.sub_apply,mul_one] using mul_le_mul_of_nonneg_left (hW x) (norm_nonneg (f x - g x)))
            _ = ‖f - g‖ := by
              rw [L1.norm_eq_integral_norm]
              apply integral_congr_ae
              filter_upwards [Lp.coeFn_sub f g] with x hx
              rw [hx]
              rfl
        exact hLip.continuous
      · intro f g hfg _ hf
        rw [← VectorMeasure.integral_congr_ae hfg, hf]
        apply integral_congr_ae
        filter_upwards [hfg] with x hx
        rw [hx]
    _ = _ := hConv Y

variable [T2Space M] [SecondCountableTopology M] [IsManifold Model ∞ M]

set_option maxHeartbeats 800000 in
/-- On compactly supported smooth ambient tests, integration against the
local vector measure agrees with the actual varifold first variation.
The localization only requires the support to lie in the chosen relatively
compact set. -/
public theorem firstVariation_eq_integral_localFirstVariation
    (S : ProperImmersedSurfaceSlice M E) {U : Set E}
    (hUc : IsCompact (closure U)) {Y : E → E} (hY : ContDiff ℝ 1 Y) (hYS : tsupport Y ⊆ U) :
    surfaceVarifoldFirstVariation S.varifold Y =
      ∫ᵛ y, Y y ∂[innerSL ℝ; S.localFirstVariation U] := by
  let η := S.area.restrict (S.position ⁻¹' U)
  let H (x : M) := -S.meanCurvature x
  let ν := η.withDensityᵥ H
  have hH : Integrable H η := integrableOn_preimage_of_isCompact_closure S hUc S.continuous_meanCurvature.neg
  have hVar : ν.variation = η.withDensity (fun x ↦ ‖H x‖ₑ) := Measure.variation_withDensityᵥ hH
  let _ : IsFiniteMeasure ν.variation := by
    refine ⟨?_⟩
    rw [hVar, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hH.hasFiniteIntegral
  have hYc : HasCompactSupport Y := hUc.of_isClosed_subset (isClosed_tsupport Y)
    (hYS.trans subset_closure)
  obtain ⟨C,hC⟩ := hYc.exists_bound_of_continuousOn hY.continuous.continuousOn
  have hBd (y : E) : ‖Y y‖ ≤ max C 0 := by
    by_cases hy : y ∈ tsupport Y
    · exact (hC y hy).trans (le_max_left _ _)
    · have h0 : Y y = 0 := notMem_support.mp (fun h ↦ hy (subset_tsupport _ h))
      rw [h0,norm_zero]
      exact le_max_right _ _
  have hIn : ν.Integrable (Y ∘ S.position) :=
    Integrable.of_bound (hY.continuous.comp S.proper.continuous).aestronglyMeasurable
      (max C 0) (Eventually.of_forall fun x ↦ hBd (S.position x))
  rw [S.firstVariation_eq hY hYc, localFirstVariation]
  change _ = ∫ᵛ y, Y y ∂[innerSL ℝ; ν.map S.position]
  rw [VectorMeasure.integral_map S.proper.continuous.measurable
    hY.continuous.aestronglyMeasurable hIn]
  have hRep := inner_integral_withDensity_vector (Y := Y ∘ S.position) η hH hIn
  change (∫ᵛ x, Y (S.position x) ∂[innerSL ℝ; ν]) = ∫ x, ⟪Y (S.position x),H x⟫_ℝ ∂η at hRep
  rw [hRep]
  have hEq (x : M) : ⟪Y (S.position x),H x⟫_ℝ = -⟪S.meanCurvature x,Y (S.position x)⟫_ℝ := by
    change ⟪Y (S.position x), -S.meanCurvature x⟫_ℝ =
      -⟪S.meanCurvature x,Y (S.position x)⟫_ℝ
    rw [inner_neg_right, real_inner_comm]
  simp_rw [hEq, integral_neg]
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    have h0 : Y (S.position x) = 0 := notMem_support.mp (fun h ↦ hx (hYS (subset_tsupport _ h)))
    rw [h0,inner_zero_right])).symm

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
