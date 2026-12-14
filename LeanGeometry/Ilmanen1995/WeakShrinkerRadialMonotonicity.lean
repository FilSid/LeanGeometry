module

public import LeanGeometry.Ilmanen1995.WeakDilationBrakke
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local area growth of a weak static shrinker -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A radial cutoff mass about an arbitrary center, written in terms of
the square of the ratio of distance to radius. -/
@[expose] public noncomputable def weakShrinkerRadialCutoffMass
    (W : Measure (SurfaceVarifoldPoint E)) (y : E) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ q, φ (‖q.1 - y‖ ^ 2 / r ^ 2) ∂W

/-- The radius derivative is obtained by differentiating under the actual
locally finite position–plane measure over a common compact set. -/
public theorem hasDerivAt_weakShrinkerRadialCutoffMass
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (y : E) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hSupp : ∀ s ≥ 1, φ s = 0)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (weakShrinkerRadialCutoffMass W y φ)
      (∫ q, -(2 / r) * (‖q.1 - y‖ ^ 2 / r ^ 2) * deriv φ (‖q.1 - y‖ ^ 2 / r ^ 2) ∂W) r := by
  let Q (s : ℝ) (q : SurfaceVarifoldPoint E) := ‖q.1 - y‖ ^ 2 / s ^ 2
  let A (s : ℝ) (q : SurfaceVarifoldPoint E) := φ (Q s q)
  let d (s : ℝ) (q : SurfaceVarifoldPoint E) := -(2 / s) * Q s q * deriv φ (Q s q)
  let I := Icc (r / 2) (2 * r)
  let K : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' Metric.closedBall y (2 * r)
  have hK : IsCompact K := isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _)
  have hI (s : ℝ) (hs : s ∈ I) : 0 < s := (half_pos hr).trans_le hs.1
  have hQc (s : ℝ) : Continuous (Q s) :=
    ((continuous_fst.sub continuous_const).norm.pow 2).div_const _
  have hAc (s : ℝ) : Continuous (A s) := hφ.continuous.comp (hQc s)
  have hdφ := hφ.continuous_deriv_one
  have hdC (s : ℝ) : Continuous (d s) :=
    (continuous_const.mul (hQc s)).mul (hdφ.comp (hQc s))
  have hdOn : ContinuousOn (fun z : ℝ × SurfaceVarifoldPoint E ↦ d z.1 z.2) (I ×ˢ K) := by
    have hq : ContinuousOn (fun z : ℝ × SurfaceVarifoldPoint E ↦ Q z.1 z.2) (I ×ˢ K) :=
      ((((continuous_fst.comp continuous_snd).sub continuous_const).norm.pow 2).continuousOn).div
        (continuous_fst.pow 2).continuousOn (fun z hz ↦ pow_ne_zero _ (hI _ hz.1).ne')
    exact (((continuousOn_const.div continuous_fst.continuousOn (fun z (hz : z ∈ I ×ˢ K) ↦ (hI _ hz.1).ne')).neg).mul hq).mul
      (hdφ.continuousOn.comp hq (fun _ _ ↦ mem_univ _))
  have hPoint (s : ℝ) (hs : s ∈ I) (q : SurfaceVarifoldPoint E) :
      HasDerivAt (fun u ↦ A u q) (d s q) s := by
    have hq := (hasDerivAt_const s (‖q.1 - y‖ ^ 2)).div (hasDerivAt_pow 2 s)
      (pow_ne_zero _ (hI s hs).ne')
    have hd := (hφ.differentiable_one (Q s q)).hasDerivAt.comp s hq
    refine hd.congr_deriv ?_
    dsimp only [d, Q]
    norm_num
    field_simp [(hI s hs).ne']
  have hOutside (s : ℝ) (hs : s ∈ I) (q : SurfaceVarifoldPoint E) (hq : q ∉ K) : 1 < Q s q := by
    have hQ : s < ‖q.1 - y‖ := hs.2.trans_lt (lt_of_not_ge fun h ↦ hq (by
      simpa only [K, mem_preimage, Metric.mem_closedBall, dist_eq_norm] using h))
    unfold Q
    exact (lt_div_iff₀ (sq_pos_of_pos (hI _ hs))).2 (by
      simpa only [one_mul] using (sq_lt_sq₀ (hI _ hs).le (norm_nonneg _)).2 hQ)
  have hAzero (s : ℝ) (hs : s ∈ I) (q : SurfaceVarifoldPoint E) (hq : q ∉ K) : A s q = 0 :=
    hSupp _ (hOutside s hs q hq).le
  have hdzero (s : ℝ) (hs : s ∈ I) (q : SurfaceVarifoldPoint E) (hq : q ∉ K) : d s q = 0 := by
    have hEv : φ =ᶠ[𝓝 (Q s q)] fun _ ↦ (0 : ℝ) :=
      (show ∀ᶠ z in 𝓝 (Q s q), 1 < z from Ioi_mem_nhds (hOutside s hs q hq)).mono
        (fun z hz ↦ hSupp z hz.le)
    simp only [d, hEv.deriv_eq, deriv_const, mul_zero]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hdOn
  let bound : SurfaceVarifoldPoint E → ℝ := K.indicator (fun _ ↦ max 0 C)
  have hBound (q : SurfaceVarifoldPoint E) (s : ℝ) (hs : s ∈ I) : ‖d s q‖ ≤ bound q := by
    by_cases hq : q ∈ K
    · rw [show bound q = max 0 C from indicator_of_mem hq _]
      exact (hC (s,q) ⟨hs,hq⟩).trans (le_max_right _ _)
    · simp only [bound, indicator_of_notMem hq, hdzero s hs q hq, norm_zero, le_refl]
  have hBoundInt : Integrable bound W := by
    rw [show bound = K.indicator (fun _ : SurfaceVarifoldPoint E ↦ max 0 C) from rfl,
      integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_lt_top.ne
  have hrI : r ∈ I := ⟨by linarith, by linarith⟩
  have hInt : Integrable (A r) W := by
    apply (hAc r).integrable_of_hasCompactSupport
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun q hq ↦ by by_contra h; exact hq (hAzero r hrI q h)) hK.isClosed)
  have hN : ∀ᶠ s in 𝓝 r, s ∈ I := Icc_mem_nhds (by linarith) (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := W) (F := A) (F' := d) (bound := bound) hN
    (Eventually.of_forall fun s ↦ (hAc s).aestronglyMeasurable)
    hInt (hdC r).aestronglyMeasurable (Eventually.of_forall hBound)
    hBoundInt (Eventually.of_forall fun q s hs ↦ hPoint s hs q)).2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem surfaceVarifoldDivergence_smul_displacement
    {ζ : E → ℝ} (hζ : Differentiable ℝ ζ) (y : E) (q : SurfaceVarifoldPoint E) :
    surfaceVarifoldDivergence (fun x ↦ ζ x • (x-y)) q =
      2 * ζ q.1 + fderiv ℝ ζ q.1 (q.2.val (q.1-y)) := by
  obtain ⟨L, hL, hP⟩ := q.2.property
  let P := L.orthogonalProjectionOnto.toLinearMap
  have hProj : L.subtype ∘ₗ P = q.2.val.toLinearMap := by rw [← hP]; rfl
  have hPId : P ∘ₗ L.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact L.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hTrace : LinearMap.trace ℝ E q.2.val.toLinearMap = 2 := by
    rw [← hProj, LinearMap.trace_comp_comm' P L.subtype, hPId, LinearMap.trace_id, hL]
    norm_num
  have hd : fderiv ℝ (fun x ↦ ζ x • (x-y)) q.1 =
      ζ q.1 • ContinuousLinearMap.id ℝ E + (fderiv ℝ ζ q.1).smulRight (q.1-y) := by
    have hSub : DifferentiableAt ℝ (fun x : E ↦ x-y) q.1 := differentiableAt_id.sub_const y
    have hSub' : fderiv ℝ (fun x : E ↦ x-y) q.1 = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id q.1).sub_const y).fderiv
    rw [fderiv_fun_smul (hζ q.1) hSub, hSub']
  have hRankOne : ((fderiv ℝ ζ q.1).smulRight (q.1-y)).toLinearMap ∘ₗ q.2.val.toLinearMap =
      ((fderiv ℝ ζ q.1).toLinearMap ∘ₗ q.2.val.toLinearMap).smulRight (q.1-y) := by ext v; rfl
  rw [surfaceVarifoldDivergence, hd]
  have hid : (ContinuousLinearMap.id ℝ E).toLinearMap = LinearMap.id := rfl
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    hid, LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp,
    map_add, map_smul, hTrace, smul_eq_mul, hRankOne, LinearMap.trace_smulRight, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem compactSupport_of_zero_outside {X G : Type*} [TopologicalSpace X] [T2Space X] [Zero G]
    {f : X → G} {K : Set X} (hK : IsCompact K) (hZero : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f := by
  apply hK.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun x hx ↦ by by_contra hh; exact hx (hZero x hh)) hK.isClosed

/-- The differential inequality for an actual smooth radial cutoff of a
weak static shrinker. The coefficient is the bound for its lifted mean
curvature in the enclosing ball about the test center. -/
public theorem weakShrinkerRadialCutoffMass_deriv_lower
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (y : E)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ₀ : ∀ s, 0 ≤ φ s)
    (hMono : Antitone φ) (hSupp : ∀ s ≥ 1, φ s = 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    2 * weakShrinkerRadialCutoffMass W y φ r -
      r * deriv (weakShrinkerRadialCutoffMass W y φ) r ≤
      ((‖y‖ + R) / 2) * r * weakShrinkerRadialCutoffMass W y φ r := by
  let Q (x : E) := ‖x-y‖ ^ 2 / r ^ 2
  let ζ := φ ∘ Q
  let Y (x : E) := ζ x • (x-y)
  let A (q : SurfaceVarifoldPoint E) := ζ q.1
  let d (q : SurfaceVarifoldPoint E) := -(2/r) * Q q.1 * deriv φ (Q q.1)
  let K : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' Metric.closedBall y r
  let k := (‖y‖ + R) / 2
  have hζ : ContDiff ℝ 1 ζ := by
    have hQ : ContDiff ℝ 1 Q :=
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _)
    exact hφ.comp hQ
  have hY : ContDiff ℝ 1 Y := hζ.smul (contDiff_id.sub contDiff_const)
  have hQoutside (x : E) (hx : x ∉ Metric.closedBall y r) : 1 < Q x := by
    have h := lt_of_not_ge (fun h ↦ hx (by simpa only [Metric.mem_closedBall, dist_eq_norm] using h))
    unfold Q
    exact (lt_div_iff₀ (sq_pos_of_pos hr)).mpr
      (by simpa only [one_mul] using (sq_lt_sq₀ hr.le (norm_nonneg _)).2 h)
  have hζoutside (x : E) (hx : x ∉ Metric.closedBall y r) : ζ x = 0 :=
    hSupp _ (hQoutside x hx).le
  have hYc : HasCompactSupport Y :=
    compactSupport_of_zero_outside (isCompact_closedBall y r)
      (fun x hx ↦ by simp only [Y, hζoutside x hx, zero_smul])
  have hK : IsCompact K := isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _)
  have hAi : Integrable A W := (hζ.continuous.comp continuous_fst).integrable_of_hasCompactSupport
    (compactSupport_of_zero_outside hK (fun q hq ↦ hζoutside q.1 hq))
  have hQc : Continuous Q := (continuous_id.sub continuous_const).norm.pow 2 |>.div_const _
  have hdC : Continuous d :=
    (continuous_const.mul (hQc.comp continuous_fst)).mul
      (hφ.continuous_deriv_one.comp (hQc.comp continuous_fst))
  have hdI : Integrable d W := hdC.integrable_of_hasCompactSupport
    (compactSupport_of_zero_outside hK (fun q hq ↦ by
      have hEv : φ =ᶠ[𝓝 (Q q.1)] fun _ ↦ (0 : ℝ) :=
        (show ∀ᶠ z in 𝓝 (Q q.1), 1 < z from Ioi_mem_nhds (hQoutside q.1 hq)).mono
          (fun s hs ↦ hSupp s hs.le)
      simp only [d, hEv.deriv_eq, deriv_const, mul_zero]))
  have hDi := (continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDivergence hYc) (μ := W)
  have hWi := (continuous_surfaceVarifoldDriftTest hY.continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDriftTest hYc) (μ := W)
  have hD (q : SurfaceVarifoldPoint E) :
      2 * A q - r * d q ≤ surfaceVarifoldDivergence Y q := by
    let w := q.1 - y
    have hNorm : ‖q.2.val w‖ ≤ ‖w‖ := by
      obtain ⟨L, _, hL⟩ := q.2.property
      rw [← hL]
      exact L.norm_starProjection_apply_le _
    have hInner : ⟪w, q.2.val w⟫_ℝ ≤ ‖w‖ ^ 2 := by
      exact (real_inner_le_norm w (q.2.val w)).trans
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))
    have hQ : HasFDerivAt Q ((2 / r^2) • innerSL ℝ w) q.1 := by
      have hd := (((hasFDerivAt_id q.1).sub_const y).norm_sq).const_smul ((r^2)⁻¹)
      convert hd using 1
      · funext x
        simp only [Q, id_eq, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
      · ext x
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          _root_.smul_apply, smul_eq_mul, w, id_eq, div_eq_mul_inv]
        ring
    have hζD : fderiv ℝ ζ q.1 =
        deriv φ (Q q.1) • ((2/r^2) • innerSL ℝ w) :=
      ((hφ.differentiable_one _).hasDerivAt.comp_hasFDerivAt q.1 hQ).fderiv
    have hProd : deriv φ (Q q.1) * (2/r^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hMono.deriv_nonpos (by positivity)
    have hEq : 2 * A q - r * d q =
        2 * ζ q.1 + (deriv φ (Q q.1) * (2/r^2)) * ‖w‖ ^ 2 := by
      dsimp only [A, d, Q, w]
      field_simp [hr.ne']
      ring
    rw [hEq, show surfaceVarifoldDivergence Y q =
      surfaceVarifoldDivergence (fun x ↦ ζ x • (x-y)) q from rfl,
      surfaceVarifoldDivergence_smul_displacement hζ.differentiable_one y q, hζD]
    change _ ≤ 2 * ζ q.1 + (deriv φ (Q q.1) • ((2/r^2) • innerSL ℝ w)) (q.2.val w)
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hInner hProd)
  have hWpoint (q : SurfaceVarifoldPoint E) :
      surfaceVarifoldDriftTest Y q ≤ (‖y‖ + R) * r * A q := by
    by_cases hq : q ∈ K
    · have hr' : ‖q.1-y‖ ≤ r := by
        simpa only [K, mem_preimage, Metric.mem_closedBall, dist_eq_norm] using hq
      have hy : ‖q.1‖ ≤ ‖y‖ + R := by
        calc
          _ = ‖(q.1-y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖q.1-y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ ‖y‖ + R := by linarith
      have hN := (norm_surfaceVarifoldNormalPosition_le q).trans hy
      have hA₀ : 0 ≤ A q := hφ₀ _
      change ⟪surfaceVarifoldNormalPosition q, ζ q.1 • (q.1-y)⟫_ℝ ≤ _
      rw [real_inner_smul_right, show ζ q.1 = A q from rfl, mul_comm ((‖y‖ + R) * r)]
      apply mul_le_mul_of_nonneg_left _ hA₀
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul hN hr' (norm_nonneg _) ((norm_nonneg y).trans (by linarith)))
    · simp only [surfaceVarifoldDriftTest, Y, A, hζoutside q.1 hq, zero_smul,
        inner_zero_right, mul_zero, le_refl]
  have hDint : (∫ q, 2 * A q - r * d q ∂W) ≤ surfaceVarifoldFirstVariation W Y :=
    integral_mono ((hAi.const_mul 2).sub (hdI.const_mul r)) hDi hD
  have hWint := integral_mono hWi (hAi.const_mul ((‖y‖ + R) * r)) hWpoint
  have hIdent := hW Y hY hYc
  change surfaceVarifoldFirstVariation W Y = _ at hIdent
  rw [integral_sub (hAi.const_mul 2) (hdI.const_mul r), integral_const_mul, integral_const_mul] at hDint
  rw [integral_const_mul] at hWint
  have hDerivative := (hasDerivAt_weakShrinkerRadialCutoffMass W y hφ hSupp hr).deriv
  change deriv (weakShrinkerRadialCutoffMass W y φ) r = ∫ q, d q ∂W at hDerivative
  rw [hDerivative]
  change 2 * (∫ q, A q ∂W) - r * (∫ q, d q ∂W) ≤ k * r * (∫ q, A q ∂W)
  change (∫ q, surfaceVarifoldDriftTest Y q ∂W) ≤ ((‖y‖ + R) * r) * ∫ q, A q ∂W at hWint
  dsimp only [k]
  linarith only [hDint, hWint, hIdent]

/-- Exponentially corrected area monotonicity for smooth radial test
functions supported inside the outside radius. -/
public theorem monotoneOn_weakShrinkerRadialCutoffMass
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (y : E) (R : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ₀ : ∀ s, 0 ≤ φ s)
    (hMono : Antitone φ) (hSupp : ∀ s ≥ 1, φ s = 0) :
    MonotoneOn (fun r ↦ Real.exp (((‖y‖ + R)/2) * r) / r ^ 2 *
      weakShrinkerRadialCutoffMass W y φ r) (Ioo 0 R) := by
  let k := (‖y‖ + R)/2
  let M := weakShrinkerRadialCutoffMass W y φ
  let F (r : ℝ) := Real.exp (k*r) / r ^ 2 * M r
  have hD (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt F (Real.exp (k*r) / r^3 * (r * deriv M r + (k*r-2) * M r)) r := by
    have hE : HasDerivAt (fun s ↦ Real.exp (k*s)) (Real.exp (k*r) * k) r := by
      have hh := (Real.hasDerivAt_exp (k*r)).comp r ((hasDerivAt_id r).const_mul k)
      simpa [Function.comp_def] using hh
    have hm := hasDerivAt_weakShrinkerRadialCutoffMass W y hφ hSupp hr.1
    have hm' : HasDerivAt M (deriv M r) r := hm.differentiableAt.hasDerivAt
    refine ((hE.div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.1.ne')).mul hm').congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp [hr.1.ne']
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · exact fun r hr ↦ (hD r hr).continuousAt.continuousWithinAt
  · intro r hr
    exact (hD r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : r ∈ Ioo 0 R := interior_subset hr
    rw [(hD r hr').deriv]
    apply mul_nonneg (by positivity [hr'.1])
    have h := weakShrinkerRadialCutoffMass_deriv_lower W hW y hφ hφ₀ hMono hSupp hr'.1 hr'.2.le
    change 2 * M r - r * deriv M r ≤ k * r * M r at h
    linarith only [h]

/-- A sequence of smooth cutoffs converging monotonically to the indicator
of the open unit interval in squared-distance coordinates. -/
private noncomputable def radialCutoffApprox (n : ℕ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((n : ℝ) * (1-u))

private theorem contDiff_radialCutoffApprox (n : ℕ) :
    ContDiff ℝ 1 (radialCutoffApprox n) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

private theorem radialCutoffApprox_nonneg (n : ℕ) (s : ℝ) : 0 ≤ radialCutoffApprox n s :=
  Real.smoothTransition.nonneg _

private theorem radialCutoffApprox_antitone (n : ℕ) : Antitone (radialCutoffApprox n) := by
  intro s t hst
  exact Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (sub_le_sub_left hst 1) (Nat.cast_nonneg _))

private theorem radialCutoffApprox_eq_zero (n : ℕ) (s : ℝ) (hs : 1 ≤ s) : radialCutoffApprox n s = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hs))

private theorem iSup_radialCutoffApprox_mass
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (y : E) {r : ℝ} (hr : 0 < r) :
    (⨆ n, ENNReal.ofReal (weakShrinkerRadialCutoffMass W y (radialCutoffApprox n) r)) =
      surfaceVarifoldMass W (Metric.ball y r) := by
  let S : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' Metric.ball y r
  let K : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' Metric.closedBall y r
  let Q (q : SurfaceVarifoldPoint E) := ‖q.1-y‖ ^ 2 / r^2
  let F (n : ℕ) (q : SurfaceVarifoldPoint E) := ENNReal.ofReal (radialCutoffApprox n (Q q))
  have hS : MeasurableSet S := measurable_fst measurableSet_ball
  have hK : IsCompact K := isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall _ _)
  have hQ (q : SurfaceVarifoldPoint E) : q ∈ S ↔ Q q < 1 := by
    change dist q.1 y < r ↔ ‖q.1-y‖ ^ 2 / r^2 < 1
    rw [div_lt_iff₀ (sq_pos_of_pos hr), one_mul, dist_eq_norm,
      sq_lt_sq₀ (norm_nonneg _) hr.le]
  have hFc (n : ℕ) : Continuous (fun q ↦ radialCutoffApprox n (Q q)) :=
    (contDiff_radialCutoffApprox n).continuous.comp
      (((continuous_fst.sub continuous_const).norm.pow 2).div_const _)
  have hFi (n : ℕ) : Integrable (fun q ↦ radialCutoffApprox n (Q q)) W := by
    apply (hFc n).integrable_of_hasCompactSupport
    apply compactSupport_of_zero_outside hK
    intro q hq
    have hnS : q ∉ S := fun h ↦ hq (Metric.ball_subset_closedBall h)
    exact radialCutoffApprox_eq_zero n _ (le_of_not_gt (fun h ↦ hnS ((hQ q).mpr h)))
  have hEq (n : ℕ) : ENNReal.ofReal (weakShrinkerRadialCutoffMass W y (radialCutoffApprox n) r) =
      ∫⁻ q, F n q ∂W :=
    ofReal_integral_eq_lintegral_ofReal (hFi n)
      (Eventually.of_forall fun q ↦ radialCutoffApprox_nonneg n (Q q))
  have hM : Monotone F := by
    intro i j hij q
    by_cases hq : Q q < 1
    · exact ENNReal.ofReal_le_ofReal (Real.smoothTransition.monotone
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (sub_nonneg.mpr hq.le)))
    · simp only [F, radialCutoffApprox_eq_zero _ _ (le_of_not_gt hq), ENNReal.ofReal_zero, le_refl]
  have hLim (q : SurfaceVarifoldPoint E) : (⨆ n, F n q) = S.indicator (fun _ ↦ 1) q := by
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq]
      apply le_antisymm
      · exact iSup_le (fun n ↦ (ENNReal.ofReal_le_ofReal (Real.smoothTransition.le_one _)).trans_eq
          ENNReal.ofReal_one)
      · have hq' : 0 < 1-Q q := sub_pos.mpr ((hQ q).mp hq)
        obtain ⟨n, hn⟩ := exists_nat_ge (1 / (1-Q q))
        have h : 1 ≤ (n : ℝ) * (1-Q q) := (div_le_iff₀ hq').mp hn
        exact (by simp only [F, radialCutoffApprox, Real.smoothTransition.one_of_one_le h,
          ENNReal.ofReal_one] : F n q = 1).ge.trans (le_iSup (fun n ↦ F n q) n)
    · simp only [indicator_of_notMem hq, F,
        radialCutoffApprox_eq_zero _ _ (le_of_not_gt (fun h ↦ hq ((hQ q).mpr h))),
        ENNReal.ofReal_zero, iSup_const]
  simp_rw [hEq]
  rw [← lintegral_iSup (fun n ↦ (hFc n).measurable.ennreal_ofReal) hM]
  have hpoint : (fun q ↦ ⨆ n, F n q) = S.indicator (fun _ ↦ 1) := funext hLim
  rw [hpoint, lintegral_indicator hS, lintegral_const, one_mul, Measure.restrict_apply_univ,
    surfaceVarifoldMass, Measure.map_apply measurable_fst measurableSet_ball]

/-- Local area-ratio monotonicity of a weak static shrinker. On radii
below `R`, the lifted mean-curvature bound is `(‖y‖+R)/2`. The correction
and mass are stated in the extended nonnegative reals so no conversion
of the ball measure is needed. -/
public theorem monotoneOn_weakStaticShrinker_ball_area_ratio
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (y : E) (R : ℝ) :
    MonotoneOn (fun r ↦ ENNReal.ofReal (Real.exp (((‖y‖ + R)/2) * r) / r^2) *
      surfaceVarifoldMass W (Metric.ball y r)) (Ioo 0 R) := by
  intro r hr s hs hrs
  dsimp only
  rw [← iSup_radialCutoffApprox_mass W y hr.1, ← iSup_radialCutoffApprox_mass W y hs.1,
    ENNReal.mul_iSup, ENNReal.mul_iSup]
  apply iSup_mono
  intro n
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (monotoneOn_weakShrinkerRadialCutoffMass W hW y R
      (contDiff_radialCutoffApprox n) (radialCutoffApprox_nonneg n)
      (radialCutoffApprox_antitone n) (radialCutoffApprox_eq_zero n) hr hs hrs)

/-- With the correction for a strictly larger enclosing radius, the local
ratio is strictly increasing once the inner ball has positive mass. This
asserts strict growth between positive radii. -/
public theorem weakStaticShrinker_ball_area_ratio_lt
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (y : E) {r s R : ℝ}
    (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (hMass : 0 < surfaceVarifoldMass W (Metric.ball y r)) :
    ENNReal.ofReal (Real.exp (((‖y‖ + R)/2) * r) / r^2) * surfaceVarifoldMass W (Metric.ball y r) <
      ENNReal.ofReal (Real.exp (((‖y‖ + R)/2) * s) / s^2) * surfaceVarifoldMass W (Metric.ball y s) := by
  let ρ (T t : ℝ) := ENNReal.ofReal (Real.exp (((‖y‖ + T)/2) * t) / t^2) *
    surfaceVarifoldMass W (Metric.ball y t)
  let S := (s+R)/2
  have hsS : s < S := by unfold S; linarith
  have hSR : S < R := by unfold S; linarith
  have hs : 0 < s := hr.trans hrs
  have hk : 0 < (R-S)/2 := half_pos (sub_pos.mpr hSR)
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hFin : surfaceVarifoldMass W (Metric.ball y r) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall y r).measure_lt_top).ne
  have hρpos : ρ S r ≠ 0 := mul_ne_zero
    ((ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (sq_pos_of_pos hr))).ne') hMass.ne'
  have hρfin : ρ S r ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin
  have hScale (t : ℝ) : ρ R t = ENNReal.ofReal (Real.exp ((R-S)/2 * t)) * ρ S t := by
    unfold ρ
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  have hExp : ENNReal.ofReal (Real.exp ((R-S)/2 * r)) < ENNReal.ofReal (Real.exp ((R-S)/2 * s)) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hrs hk))
  have hMono : ρ S r ≤ ρ S s :=
    monotoneOn_weakStaticShrinker_ball_area_ratio W hW y S
      ⟨hr, hrs.trans hsS⟩ ⟨hs,hsS⟩ hrs.le
  change ρ R r < ρ R s
  rw [hScale, hScale]
  exact (ENNReal.mul_lt_mul_left hρpos hρfin hExp).trans_le (mul_le_mul_right hMono _)

end LeanGeometry.Ilmanen1995
