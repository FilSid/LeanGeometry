module

public import LeanGeometry.Ilmanen1995.WeakStaticShrinkerLimit
public import LeanGeometry.Ilmanen1995.ParabolicSurfaceVarifold
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mass evolution of a weak static shrinker under dilation -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_eq_zero_off_tsupport {φ : E → ℝ} {x : E} (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 := by
  have hzero : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    (isClosed_tsupport φ).isOpen_compl.eventually_mem hx |>.mono fun y hy ↦
      notMem_support.mp (fun hn ↦ hy (subset_tsupport φ hn))
  rw [hzero.fderiv_eq]
  simp only [fderiv_const_apply]

/-- For a signed compactly supported spatial test, differentiate the actual
two-dimensional area dilation against a measure finite on compact sets. -/
public theorem hasDerivAt_integral_dilateAreaMeasure_sqrt_neg
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun s ↦ ∫ x, φ x ∂dilateAreaMeasure (Real.sqrt (-s)) μ)
      (∫ x, -φ (Real.sqrt (-t) • x) -
        (Real.sqrt (-t) / 2) * fderiv ℝ φ (Real.sqrt (-t) • x) x ∂μ) t := by
  let a (s : ℝ) := Real.sqrt (-s)
  let A (s : ℝ) (x : E) := (-s) * φ (a s • x)
  let dA (s : ℝ) (x : E) := -φ (a s • x) - (a s / 2) * fderiv ℝ φ (a s • x) x
  have ha : Continuous a := Real.continuous_sqrt.comp continuous_neg
  have hA (s : ℝ) : Continuous (A s) :=
    continuous_const.mul (hφ.continuous.comp (continuous_const.smul continuous_id))
  have hdA : Continuous (fun z : ℝ × E ↦ dA z.1 z.2) := by
    have hMul : Continuous (fun z : ℝ × E ↦ a z.1 • z.2) := (ha.comp continuous_fst).smul continuous_snd
    have hD := (hφ.continuous_fderiv one_ne_zero).comp hMul |>.clm_apply continuous_snd
    exact (hφ.continuous.comp hMul).neg.sub (((ha.comp continuous_fst).div_const 2).mul hD)
  have hPoint (s : ℝ) (hs : s < 0) (x : E) :
      HasDerivAt (fun u ↦ A u x) (dA s x) s := by
    have ha₀ : 0 < a s := Real.sqrt_pos.mpr (neg_pos.mpr hs)
    have hASq : a s ^ 2 = -s := Real.sq_sqrt (neg_nonneg.mpr hs.le)
    have hScale : HasDerivAt a (-(1 / (2 * a s))) s := by
      have h := (Real.hasDerivAt_sqrt (neg_ne_zero.mpr hs.ne)).comp s (hasDerivAt_id s).neg
      rw [mul_neg_one] at h
      exact h
    have hP := ((hφ.differentiable_one (a s • x)).hasFDerivAt).comp_hasDerivAt s
      (hScale.smul_const x)
    refine ((hasDerivAt_id s).neg.mul hP).congr_deriv ?_
    dsimp only [dA, comp_apply]
    rw [map_smul, smul_eq_mul, show (-id : ℝ → ℝ) s = -s from rfl, ← hASq]
    field_simp [ha₀.ne']
    ring
  obtain ⟨R, hR, hSupp⟩ := hφc.isBounded.subset_ball_lt 0 (0 : E)
  let B := Icc (3 * t / 2) (t / 2)
  let a₀ := Real.sqrt (-(t / 2))
  let K := Metric.closedBall (0 : E) (R / a₀)
  have ha₀ : 0 < a₀ := Real.sqrt_pos.mpr (by linarith : 0 < -(t / 2))
  have hBK : IsCompact (B ×ˢ K) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have htB : t ∈ B := ⟨by linarith, by linarith⟩
  have hBneg {s : ℝ} (hs : s ∈ B) : s < 0 := hs.2.trans_lt (by linarith)
  have hScale {s : ℝ} (hs : s ∈ B) : a₀ ≤ a s :=
    Real.sqrt_le_sqrt (neg_le_neg hs.2)
  have hOutside (s : ℝ) (hs : s ∈ B) (x : E) (hx : x ∉ K) : a s • x ∉ tsupport φ := by
    intro hh
    have hxR : R / a₀ < ‖x‖ := by
      apply lt_of_not_ge
      intro hle
      exact hx (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hle)
    have hhR : ‖a s • x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hSupp hh
    have hax := mul_le_mul_of_nonneg_right (hScale hs) (norm_nonneg x)
    have hlt := (div_lt_iff₀ ha₀).mp hxR
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hhR
    exact (not_lt_of_ge ((by linarith : R ≤ a₀ * ‖x‖).trans hax)) hhR
  have hAOutside (s : ℝ) (hs : s ∈ B) (x : E) (hx : x ∉ K) : A s x = 0 := by
    have hzero : φ (a s • x) = 0 := notMem_support.mp
      (fun hh ↦ hOutside s hs x hx (subset_tsupport φ hh))
    simp only [A, hzero, mul_zero]
  have hdAOutside (s : ℝ) (hs : s ∈ B) (x : E) (hx : x ∉ K) : dA s x = 0 := by
    have h := hOutside s hs x hx
    have hzero : φ (a s • x) = 0 := notMem_support.mp (fun hh ↦ h (subset_tsupport φ hh))
    simp only [dA, hzero, fderiv_eq_zero_off_tsupport h, zero_apply, mul_zero, neg_zero, sub_zero]
  obtain ⟨C, hC⟩ := hBK.exists_bound_of_continuousOn hdA.continuousOn
  let bound : E → ℝ := K.indicator (fun _ ↦ max 0 C)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hBoundInt : Integrable bound μ := by
    rw [show bound = K.indicator (fun _ : E ↦ max 0 C) from rfl, integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_lt_top.ne
  have hBound (x : E) (s : ℝ) (hs : s ∈ B) : ‖dA s x‖ ≤ bound x := by
    by_cases hx : x ∈ K
    · unfold bound
      rw [indicator_of_mem hx]
      exact (hC (s, x) ⟨hs, hx⟩).trans (le_max_right _ _)
    · simp only [hdAOutside s hs x hx, norm_zero, bound, indicator_of_notMem hx, le_refl]
  have hN : ∀ᶠ s in 𝓝 t, s ∈ B := Icc_mem_nhds (by linarith) (by linarith)
  have hInt : Integrable (A t) μ := by
    apply (hA t).integrable_of_hasCompactSupport
    apply hK.of_isClosed_subset isClosed_closure
    exact closure_minimal (fun x hx ↦ by
      by_contra h; exact hx (hAOutside t htB x h)) hK.isClosed
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := A) (F' := dA) (bound := bound) hN
    (Eventually.of_forall fun s ↦ (hA s).aestronglyMeasurable) hInt
    (hdA.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall hBound) hBoundInt
    (Eventually.of_forall fun x s hs ↦ hPoint s (hBneg hs) x)).2
  apply hd.congr_of_eventuallyEq
  filter_upwards [hN] with s hs
  have hScaleM : Measurable (fun x : E ↦ a s • x) :=
    (continuous_const.smul continuous_id).measurable
  change (∫ x, φ x ∂dilateAreaMeasure (a s) μ) = ∫ x, A s x ∂μ
  rw [dilateAreaMeasure, integral_smul_measure, integral_map hScaleM.aemeasurable
    hφ.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal (sq_nonneg (a s)),
    show a s ^ 2 = -s from Real.sq_sqrt (neg_nonneg.mpr (hBneg hs).le), smul_eq_mul,
    ← integral_const_mul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The tangential divergence of the radial test `φ(x) x` includes the
surface dimension exactly. -/
public theorem surfaceVarifoldDivergence_smul_position
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) (q : SurfaceVarifoldPoint E) :
    surfaceVarifoldDivergence (fun x ↦ φ x • x) q =
      2 * φ q.1 + fderiv ℝ φ q.1 (q.2.val q.1) := by
  obtain ⟨L, hL, hP⟩ := q.2.property
  let P := L.orthogonalProjectionOnto.toLinearMap
  have hProj : L.subtype ∘ₗ P = q.2.val.toLinearMap := by
    rw [← hP]
    rfl
  have hPId : P ∘ₗ L.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact L.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hTrace : LinearMap.trace ℝ E q.2.val.toLinearMap = 2 := by
    rw [← hProj, LinearMap.trace_comp_comm' P L.subtype, hPId, LinearMap.trace_id, hL]
    norm_num
  have hRankOne : ((fderiv ℝ φ q.1).smulRight q.1).toLinearMap ∘ₗ q.2.val.toLinearMap =
      ((fderiv ℝ φ q.1).toLinearMap ∘ₗ q.2.val.toLinearMap).smulRight q.1 := by
    ext v
    rfl
  have hd : fderiv ℝ (fun x ↦ φ x • x) q.1 =
      φ q.1 • ContinuousLinearMap.id ℝ E + (fderiv ℝ φ q.1).smulRight q.1 := by
    exact (fderiv_fun_smul (hφ q.1) differentiableAt_id).trans (by rw [fderiv_id]; rfl)
  rw [surfaceVarifoldDivergence, hd]
  have hid : (ContinuousLinearMap.id ℝ E).toLinearMap = LinearMap.id := rfl
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    hid, LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp,
    map_add, map_smul, hTrace, smul_eq_mul, hRankOne, LinearMap.trace_smulRight, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasCompactSupport_over_position {f : SurfaceVarifoldPoint E → ℝ}
    {K : Set E} (hK : IsCompact K) (hZero : ∀ q, q.1 ∉ K → f q = 0) : HasCompactSupport f := by
  change IsCompact (closure (support f))
  apply (isProperMap_fst_of_compactSpace.isCompact_preimage hK).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hK.isClosed.preimage continuous_fst)
  intro q hq
  by_contra h
  exact hq (hZero q h)

/-- For the weak static equation on the plane carrier, split the dilation
speed into tangential drift and actual normal shrinker displacement. -/
public theorem integral_weakShrinker_reference_dilation_rate
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {a : ℝ} (ha : 0 < a)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∫ q, -φ (a • q.1) - (a / 2) * fderiv ℝ φ (a • q.1) q.1 ∂W) =
      ∫ q, (-(a / 2)) * fderiv ℝ φ (a • q.1) (surfaceVarifoldNormalPosition q) -
        (1 / 4 : ℝ) * φ (a • q.1) * ‖surfaceVarifoldNormalPosition q‖ ^ 2 ∂W := by
  let ψ (x : E) := φ (a • x)
  let Y (x : E) := ψ x • x
  let N := surfaceVarifoldNormalPosition (E := E)
  let dN (q : SurfaceVarifoldPoint E) := fderiv ℝ φ (a • q.1) (N q)
  let dT (q : SurfaceVarifoldPoint E) := surfaceVarifoldDivergence Y q
  let w (q : SurfaceVarifoldPoint E) := surfaceVarifoldDriftTest Y q
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.smul contDiff_id)
  have hψc : HasCompactSupport ψ := hφc.comp_smul ha.ne'
  have hY : ContDiff ℝ 1 Y := hψ.smul contDiff_id
  have hYc : HasCompactSupport Y := hψc.smul_right
  have hdNCont : Continuous dN :=
    ((hφ.continuous_fderiv one_ne_zero).comp (continuous_const.smul continuous_fst)).clm_apply
      continuous_surfaceVarifoldNormalPosition
  have hdNc : HasCompactSupport dN := by
    refine hasCompactSupport_over_position hψc fun q hq ↦ ?_
    have heq : a • q.1 ∉ tsupport φ := by
      intro h
      apply hq
      let e : E ≃ₜ E := Homeomorph.smulOfNeZero a ha.ne'
      have hSupp : e ⁻¹' tsupport φ = tsupport ψ := e.preimage_closure (support φ)
      rw [← hSupp]
      exact h
    simp only [dN, fderiv_eq_zero_off_tsupport heq, zero_apply]
  have hdNI := hdNCont.integrable_of_hasCompactSupport hdNc (μ := W)
  have hdTI : Integrable dT W := (continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDivergence hYc)
  have hwI : Integrable w W := (continuous_surfaceVarifoldDriftTest hY.continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDriftTest hYc)
  have hδ : (∫ q, dT q ∂W) = (1 / 2 : ℝ) * ∫ q, w q ∂W := hW Y hY hYc
  have hDiv (q : SurfaceVarifoldPoint E) : dT q =
      2 * φ (a • q.1) + a * fderiv ℝ φ (a • q.1) (q.2.val q.1) := by
    rw [show dT q = surfaceVarifoldDivergence (fun x ↦ ψ x • x) q from rfl,
      surfaceVarifoldDivergence_smul_position hψ.differentiable_one q]
    have hs : HasFDerivAt (fun x : E ↦ a • x) (a • ContinuousLinearMap.id ℝ E) q.1 :=
      (hasFDerivAt_id q.1).const_smul a
    change 2 * φ (a • q.1) + fderiv ℝ ψ q.1 (q.2.val q.1) = _
    have hDer : fderiv ℝ ψ q.1 =
        (fderiv ℝ φ (a • q.1)).comp (a • ContinuousLinearMap.id ℝ E) :=
      ((hφ.differentiable_one (a • q.1)).hasFDerivAt.comp q.1 hs).fderiv
    rw [hDer]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]
  have hw (q : SurfaceVarifoldPoint E) : w q = φ (a • q.1) * ‖N q‖ ^ 2 := by
    obtain ⟨L, _, hL⟩ := q.2.property
    have hN : N q = Lᗮ.starProjection q.1 := by
      unfold N surfaceVarifoldNormalPosition
      rw [← hL, L.starProjection_orthogonal_val]
    unfold w surfaceVarifoldDriftTest Y
    rw [real_inner_smul_right]
    change ψ q.1 * ⟪N q, q.1⟫_ℝ = _
    let P := Lᗮ
    have hId : P.starProjection (P.starProjection q.1) = P.starProjection q.1 :=
      Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem q.1)
    have hp := P.inner_starProjection_left_eq_right (P.starProjection q.1) q.1
    rw [hId, real_inner_self_eq_norm_sq] at hp
    change φ (a • q.1) * ⟪N q, q.1⟫_ℝ = _
    rw [hN, hp]
  calc
    _ = ∫ q, (-(1 / 2 : ℝ)) * dT q + (-(a / 2)) * dN q ∂W := by
      apply integral_congr_ae
      filter_upwards with q
      rw [hDiv]
      unfold dN N surfaceVarifoldNormalPosition
      rw [map_sub]
      ring
    _ = (-(1 / 2 : ℝ)) * (∫ q, dT q ∂W) + (-(a / 2)) * (∫ q, dN q ∂W) := by
      rw [integral_add (hdTI.const_mul _) (hdNI.const_mul _), integral_const_mul, integral_const_mul]
    _ = (-(a / 2)) * (∫ q, dN q ∂W) - (1 / 4 : ℝ) * (∫ q, w q ∂W) := by rw [hδ]; ring
    _ = _ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hdNI.const_mul _) (hwI.const_mul _)]
      apply integral_congr_ae
      filter_upwards with q
      rw [hw]
      ring

/-- The explicit negative-time evolution of the position–plane measure
whose time-minus-one slice is `W`. -/
@[expose] public noncomputable def weakShrinkerDilatedVarifold
    (W : Measure (SurfaceVarifoldPoint E)) (t : ℝ) : Measure (SurfaceVarifoldPoint E) :=
  parabolicSurfaceVarifoldRescale 0 (Real.sqrt (-t))⁻¹ W

omit [MeasurableSpace E] [BorelSpace E] in
/-- Normal shrinker velocity on the position–plane carrier. It may depend
on the plane as well as the position. -/
@[expose] public noncomputable def weakShrinkerLiftedMeanCurvature
    (t : ℝ) (q : SurfaceVarifoldPoint E) : E :=
  -(1 / (2 * -t)) • surfaceVarifoldNormalPosition q

/-- The mass of the explicit trajectory is the area measure obtained by
the same homothety and its two-dimensional factor. -/
public theorem surfaceVarifoldMass_weakShrinkerDilatedVarifold
    (W : Measure (SurfaceVarifoldPoint E)) (t : ℝ) :
    surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) =
      dilateAreaMeasure (Real.sqrt (-t)) (surfaceVarifoldMass W) := by
  simp only [weakShrinkerDilatedVarifold, surfaceVarifoldMass_parabolicSurfaceVarifoldRescale,
    parabolicAreaRescale_zero, inv_inv]

/-- Exact signed mass evolution of a weak static shrinker under its explicit
dilation. All normal-velocity integrals are on the varifold carrier. No
rectifiability, integrality, or descent of the normal field is assumed. -/
public theorem hasDerivAt_weakShrinkerDilatedVarifold_mass
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {t : ℝ} (ht : t < 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    HasDerivAt
      (fun s ↦ ∫ x, φ x ∂surfaceVarifoldMass (weakShrinkerDilatedVarifold W s))
      (∫ q, fderiv ℝ φ q.1 (weakShrinkerLiftedMeanCurvature t q) -
        φ q.1 * ‖weakShrinkerLiftedMeanCurvature t q‖ ^ 2 ∂weakShrinkerDilatedVarifold W t) t := by
  let a := Real.sqrt (-t)
  let μ := surfaceVarifoldMass W
  let Q (q : SurfaceVarifoldPoint E) : SurfaceVarifoldPoint E := (a • q.1, q.2)
  let N := surfaceVarifoldNormalPosition (E := E)
  let H := weakShrinkerLiftedMeanCurvature (E := E) t
  let R (q : SurfaceVarifoldPoint E) := fderiv ℝ φ q.1 (H q) - φ q.1 * ‖H q‖ ^ 2
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hASq : a ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have hQ : Measurable Q := ((continuous_const.smul continuous_fst).prodMk continuous_snd).measurable
  have hR : Continuous R := by
    have hH : Continuous H := continuous_const.smul continuous_surfaceVarifoldNormalPosition
    exact (((hφ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply hH).sub
      ((hφ.continuous.comp continuous_fst).mul (hH.norm.pow 2))
  simp only [surfaceVarifoldMass_weakShrinkerDilatedVarifold]
  refine (hasDerivAt_integral_dilateAreaMeasure_sqrt_neg μ hφ hφc ht).congr_deriv ?_
  have hCont : Continuous (fun x ↦ -φ (a • x) - (a / 2) * fderiv ℝ φ (a • x) x) :=
    (hφ.continuous.comp (continuous_const.smul continuous_id)).neg.sub
      (continuous_const.mul (((hφ.continuous_fderiv one_ne_zero).comp
        (continuous_const.smul continuous_id)).clm_apply continuous_id))
  change (∫ x, -φ (a • x) - (a / 2) * fderiv ℝ φ (a • x) x ∂μ) =
    ∫ q, R q ∂weakShrinkerDilatedVarifold W t
  unfold μ surfaceVarifoldMass
  rw [integral_map measurable_fst.aemeasurable hCont.aestronglyMeasurable]
  rw [integral_weakShrinker_reference_dilation_rate W hW ha hφ hφc]
  have hDil : weakShrinkerDilatedVarifold W t = ENNReal.ofReal (a ^ 2) • W.map Q := by
    simp only [weakShrinkerDilatedVarifold, parabolicSurfaceVarifoldRescale, inv_inv, sub_zero, a, Q]
  rw [hDil, integral_smul_measure, integral_map hQ.aemeasurable hR.aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  have hN : N (Q q) = a • N q := by
    change a • q.1 - q.2.val (a • q.1) = a • (q.1 - q.2.val q.1)
    rw [map_smul, smul_sub]
  have hH (v : SurfaceVarifoldPoint E) : H v = -(1 / (2 * -t)) • N v := rfl
  change (-(a / 2)) * fderiv ℝ φ (a • q.1) (N q) -
    (1 / 4 : ℝ) * φ (a • q.1) * ‖N q‖ ^ 2 = a ^ 2 * R (Q q)
  unfold R
  rw [hH, hN, smul_smul, map_smul, smul_eq_mul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ← hASq]
  change _ = a ^ 2 * ((-(1 / (2 * a ^ 2)) * a) * fderiv ℝ φ (a • q.1) (N q) -
    φ (a • q.1) * ((-(1 / (2 * a ^ 2)) * a) ^ 2 * ‖N q‖ ^ 2))
  field_simp [ha.ne']
  ring

/-- The normal velocity in the lifted evolution represents its actual weak
first variation at every negative time. -/
public theorem surfaceVarifoldFirstVariation_weakShrinkerDilatedVarifold
    (W : Measure (SurfaceVarifoldPoint E)) (hW : IsWeakStaticSurfaceShrinker W) {t : ℝ} (ht : t < 0)
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hYc : HasCompactSupport Y) :
    surfaceVarifoldFirstVariation (weakShrinkerDilatedVarifold W t) Y =
      -(∫ q, ⟪weakShrinkerLiftedMeanCurvature t q, Y q.1⟫_ℝ ∂weakShrinkerDilatedVarifold W t) := by
  let a := Real.sqrt (-t)
  let Q (q : SurfaceVarifoldPoint E) : SurfaceVarifoldPoint E := (a • q.1, q.2)
  let N := surfaceVarifoldNormalPosition (E := E)
  let H := weakShrinkerLiftedMeanCurvature (E := E) t
  let Y₀ (x : E) := Y (a • x)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hASq : a ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have hQ : Measurable Q := ((continuous_const.smul continuous_fst).prodMk continuous_snd).measurable
  have hY₀ : ContDiff ℝ 1 Y₀ := hY.comp (contDiff_const.smul contDiff_id)
  have hY₀c : HasCompactSupport Y₀ := hYc.comp_smul ha.ne'
  have hHCont : Continuous H := continuous_const.smul continuous_surfaceVarifoldNormalPosition
  have hDot : Continuous (fun q : SurfaceVarifoldPoint E ↦ ⟪H q, Y q.1⟫_ℝ) :=
    hHCont.inner (hY.continuous.comp continuous_fst)
  have hDil : weakShrinkerDilatedVarifold W t = ENNReal.ofReal (a ^ 2) • W.map Q := by
    simp only [weakShrinkerDilatedVarifold, parabolicSurfaceVarifoldRescale, inv_inv, sub_zero, a, Q]
  have hDiv (q : SurfaceVarifoldPoint E) :
      surfaceVarifoldDivergence Y₀ q = a * surfaceVarifoldDivergence Y (Q q) := by
    have hs : HasFDerivAt (fun x : E ↦ a • x) (a • ContinuousLinearMap.id ℝ E) q.1 :=
      (hasFDerivAt_id q.1).const_smul a
    have hd : fderiv ℝ Y₀ q.1 = (fderiv ℝ Y (a • q.1)).comp (a • ContinuousLinearMap.id ℝ E) :=
      ((hY.differentiable_one (a • q.1)).hasFDerivAt.comp q.1 hs).fderiv
    have hS : (fderiv ℝ Y (a • q.1)).comp (a • ContinuousLinearMap.id ℝ E) =
        a • fderiv ℝ Y (a • q.1) := by ext v; simp
    unfold surfaceVarifoldDivergence
    rw [hd, hS, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_comp, map_smul, smul_eq_mul]
  have hN (q : SurfaceVarifoldPoint E) : N (Q q) = a • N q := by
    change a • q.1 - q.2.val (a • q.1) = a • (q.1 - q.2.val q.1)
    rw [map_smul, smul_sub]
  have hw (q : SurfaceVarifoldPoint E) :
      (a / 2) * surfaceVarifoldDriftTest Y₀ q = a ^ 2 * (-⟪H (Q q), Y (Q q).1⟫_ℝ) := by
    change (a / 2) * ⟪N q, Y (a • q.1)⟫_ℝ =
      a ^ 2 * (-⟪-(1 / (2 * -t)) • N (Q q), Y (a • q.1)⟫_ℝ)
    rw [hN, smul_smul, real_inner_smul_left, ← hASq]
    field_simp [ha.ne']
  rw [hDil, surfaceVarifoldFirstVariation, integral_smul_measure,
    integral_map hQ.aemeasurable (continuous_surfaceVarifoldDivergence hY).aestronglyMeasurable,
    integral_smul_measure, integral_map hQ.aemeasurable hDot.aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, smul_eq_mul]
  change a ^ 2 * (∫ q, surfaceVarifoldDivergence Y (Q q) ∂W) =
    -(a ^ 2 * ∫ q, ⟪H (Q q), Y (Q q).1⟫_ℝ ∂W)
  calc
    _ = a * surfaceVarifoldFirstVariation W Y₀ := by
      unfold surfaceVarifoldFirstVariation
      simp_rw [hDiv, integral_const_mul]
      ring
    _ = (a / 2) * ∫ q, surfaceVarifoldDriftTest Y₀ q ∂W := by rw [hW Y₀ hY₀ hY₀c]; ring
    _ = _ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_neg]
      apply integral_congr_ae
      filter_upwards with q
      exact (hw q).trans (by ring)

end LeanGeometry.Ilmanen1995
