module

public import LeanGeometry.Ilmanen1995.ParabolicDefectCylinder
public import LeanGeometry.Ilmanen1995.NormalizedAreaLimit
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-! # The logarithmic time coordinate of a negative-time material flow -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

/-- Negative physical time associated to normalized logarithmic time. -/
@[expose] public noncomputable def normalizedFlowTime (u : ℝ) : ℝ := -Real.exp (-u)

/-- Logarithmic time on the negative physical half-line. -/
@[expose] public noncomputable def normalizedFlowClock (t : ℝ) : ℝ := -Real.log (-t)

/-- Ambient dilation in the normalized flow. -/
@[expose] public noncomputable def normalizedFlowFactor (u : ℝ) : ℝ := Real.exp (u / 2)

public theorem normalizedFlowTime_lt_zero (u : ℝ) : normalizedFlowTime u < 0 :=
  neg_lt_zero.mpr (Real.exp_pos _)

public theorem normalizedFlowTime_strictMono : StrictMono normalizedFlowTime :=
  fun _ _ h ↦ neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg h))

public theorem hasDerivAt_normalizedFlowTime (u : ℝ) :
    HasDerivAt normalizedFlowTime (-normalizedFlowTime u) u := by
  have h := ((hasDerivAt_id u).neg.exp).neg
  change HasDerivAt (fun t ↦ -Real.exp (-t)) (-(-Real.exp (-u))) u
  convert h using 1
  · funext t
    rfl
  · simp

@[simp] public theorem normalizedFlowClock_time (u : ℝ) :
    normalizedFlowClock (normalizedFlowTime u) = u := by
  simp [normalizedFlowClock,normalizedFlowTime,Real.log_exp]

public theorem normalizedFlowTime_clock {t : ℝ} (ht : t < 0) :
    normalizedFlowTime (normalizedFlowClock t) = t := by
  unfold normalizedFlowClock normalizedFlowTime
  rw [neg_neg,Real.exp_log (neg_pos.mpr ht),neg_neg]

@[simp] public theorem normalizedFlowTime_zero : normalizedFlowTime 0 = -1 := by
  simp [normalizedFlowTime]

public theorem normalizedFlowFactor_pos (u : ℝ) : 0 < normalizedFlowFactor u := Real.exp_pos _

public theorem normalizedFlowFactor_sq (u : ℝ) :
    normalizedFlowFactor u ^ 2 = (-normalizedFlowTime u)⁻¹ := by
  rw [normalizedFlowFactor, normalizedFlowTime, neg_neg, ← Real.exp_neg, pow_two, ← Real.exp_add]
  congr 1
  ring

public theorem normalizedFlowFactor_eq_sqrt_inv (u : ℝ) :
    normalizedFlowFactor u = (Real.sqrt (-normalizedFlowTime u))⁻¹ := by
  have hs : 0 ≤ Real.sqrt (-normalizedFlowTime u) := Real.sqrt_nonneg _
  apply le_antisymm
  · apply le_of_pow_le_pow_left₀ two_ne_zero (inv_nonneg.mpr hs)
    rw [normalizedFlowFactor_sq,inv_pow,Real.sq_sqrt (neg_nonneg.mpr (normalizedFlowTime_lt_zero u).le)]
  · apply le_of_pow_le_pow_left₀ two_ne_zero (normalizedFlowFactor_pos u).le
    rw [normalizedFlowFactor_sq,inv_pow,Real.sq_sqrt (neg_nonneg.mpr (normalizedFlowTime_lt_zero u).le)]

/-- The logarithmic-time change of variables on a closed-ended negative
window has Jacobian \(1/(-t)\). -/
public theorem lintegral_normalizedFlowTime (u v : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ τ in Ioc u v, g τ) =
      ∫⁻ t in Ioc (normalizedFlowTime u) (normalizedFlowTime v),
        ENNReal.ofReal ((-t)⁻¹) * g (normalizedFlowClock t) := by
  have hContinuous : Continuous normalizedFlowTime := by unfold normalizedFlowTime; fun_prop
  rw [← hContinuous.image_Ioc_of_strictMono normalizedFlowTime_strictMono]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
    (fun t _ ↦ (hasDerivAt_normalizedFlowTime t).hasDerivWithinAt)
    normalizedFlowTime_strictMono.injective.injOn]
  apply lintegral_congr fun τ ↦ ?_
  have hpos := neg_pos.mpr (normalizedFlowTime_lt_zero τ)
  rw [normalizedFlowClock_time,abs_of_pos hpos,← mul_assoc,← ENNReal.ofReal_mul hpos.le,
    mul_inv_cancel₀ hpos.ne',ENNReal.ofReal_one,one_mul]

variable {M E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized parametrization retains the material point. -/
@[expose] public noncomputable def normalizedFlowPosition (F : ℝ × M → E) (z : ℝ × M) : E :=
  normalizedFlowFactor z.1 • F (normalizedFlowTime z.1,z.2)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem normalizedFlowTime_contDiff (n : WithTop ℕ∞) :
    ContDiff ℝ n normalizedFlowTime := by unfold normalizedFlowTime; fun_prop

private theorem hasDerivAt_normalizedFlowFactor (u : ℝ) :
    HasDerivAt normalizedFlowFactor ((1/2 : ℝ) * normalizedFlowFactor u) u := by
  have h := ((hasDerivAt_id u).div_const 2).exp
  change HasDerivAt (fun t ↦ Real.exp (t/2)) ((1/2 : ℝ) * Real.exp (u/2)) u
  simpa only [id_eq,mul_comm] using h

private theorem fderiv_normalizedFlowPosition {F : ℝ × X → E} {z : ℝ × X}
    (hF : DifferentiableAt ℝ F (normalizedFlowTime z.1,z.2)) (w : ℝ × X) :
    fderiv ℝ (normalizedFlowPosition F) z w =
      normalizedFlowFactor z.1 • fderiv ℝ F (normalizedFlowTime z.1,z.2)
        ((-normalizedFlowTime z.1)*w.1,w.2) +
        (((1/2 : ℝ) * normalizedFlowFactor z.1) * w.1) • F (normalizedFlowTime z.1,z.2) := by
  have hTime := (hasDerivAt_normalizedFlowTime z.1).comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hScale := (hasDerivAt_normalizedFlowFactor z.1).comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hIn := hTime.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have h := hScale.smul (hF.hasFDerivAt.comp z hIn)
  change fderiv ℝ _ z w = _
  rw [show fderiv ℝ (normalizedFlowPosition F) z = _ from h.fderiv]
  rfl

/-- The time-dependent normalization of an actual MCF chart has velocity
\(\widetilde H+X/2\). Its spatial chart remains an immersion. -/
public theorem material_chart_normalizedFlowPosition [FiniteDimensional ℝ E]
    {I : Set ℝ} {U : Set X} (hI : IsOpen I) (hU : IsOpen U) {F : ℝ × X → E}
    (e : Fin 2 → X) (hF : ContDiffOn ℝ 2 F (I ×ˢ U))
    (hImm : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0,e i)))
    {A : Set ℝ} (hFlow : ∀ z ∈ (A ∩ I) ×ˢ U, fderiv ℝ F z (1,0) =
      chartMeanCurvatureVector (fun w ↦ F (z.1,w)) e z.2) :
    let J := normalizedFlowTime ⁻¹' I
    let G := normalizedFlowPosition F
    ContDiffOn ℝ 2 G (J ×ˢ U) ∧
      (∀ z ∈ J ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ G z (0,e i))) ∧
      (∀ z ∈ (normalizedFlowTime ⁻¹' A ∩ J) ×ˢ U, fderiv ℝ G z (1,0) =
        chartMeanCurvatureVector (fun w ↦ G (z.1,w)) e z.2 + (1/2 : ℝ) • G z) := by
  intro J G
  let q (z : ℝ × X) := (normalizedFlowTime z.1,z.2)
  have hq : ContDiff ℝ 2 q :=
    ((normalizedFlowTime_contDiff 2).comp contDiff_fst).prodMk contDiff_snd
  have ha : ContDiff ℝ 2 (fun z : ℝ × X ↦ normalizedFlowFactor z.1) := by
    unfold normalizedFlowFactor
    fun_prop
  have hm : MapsTo q (J ×ˢ U) (I ×ˢ U) := fun _ hz ↦ ⟨hz.1,hz.2⟩
  have hD (z : ℝ × X) (hz : z ∈ J ×ˢ U) : DifferentiableAt ℝ F (q z) :=
    ((hF.differentiableOn (by decide)).differentiableAt ((hI.prod hU).mem_nhds (hm hz)))
  refine ⟨ha.contDiffOn.smul (hF.comp hq.contDiffOn hm),?_,?_⟩
  · intro z hz
    change LinearIndependent ℝ (fun i ↦ fderiv ℝ (normalizedFlowPosition F) z (0,e i))
    simp_rw [fderiv_normalizedFlowPosition (hD z hz),mul_zero,zero_smul,add_zero]
    let c : ℝˣ := Units.mk0 (normalizedFlowFactor z.1) (normalizedFlowFactor_pos z.1).ne'
    have h := (hImm (q z) (hm hz)).units_smul (fun _ ↦ c)
    exact h
  · intro z hz
    have hz' : z ∈ J ×ˢ U := ⟨hz.1.2,hz.2⟩
    have hd := hD z hz'
    have hVec (v : X) : fderiv ℝ (fun w ↦ F ((q z).1,w)) (q z).2 v =
        fderiv ℝ F (q z) (0,v) :=
      DFunLike.congr_fun (hd.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (q z).1 z.2)).fderiv v
    have hi : LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w ↦ F ((q z).1,w)) (q z).2 (e i)) := by
      simpa only [hVec] using hImm (q z) (hm hz')
    let a := normalizedFlowFactor z.1
    let s := -normalizedFlowTime z.1
    have ha₀ : a ≠ 0 := (normalizedFlowFactor_pos z.1).ne'
    have hs₀ : s ≠ 0 := (neg_pos.mpr (normalizedFlowTime_lt_zero z.1)).ne'
    have hAs : a*s = a⁻¹ := by
      have hSq : a^2 = s⁻¹ := normalizedFlowFactor_sq z.1
      field_simp [ha₀]
      rw [hSq, inv_mul_cancel₀ hs₀]
    change fderiv ℝ (normalizedFlowPosition F) z (1,0) =
      chartMeanCurvatureVector (a • (fun w ↦ F ((q z).1,w))) e z.2 + (1/2 : ℝ) • (a • F (q z))
    rw [fderiv_normalizedFlowPosition hd,chartMeanCurvatureVector_ambient_smul _ _ _ hi ha₀]
    change a • fderiv ℝ F (q z) (s*1,0) + ((1/2 : ℝ)*a*1) • F (q z) = _
    rw [mul_one,mul_one,show (s,(0 : X)) = s • ((1 : ℝ),(0 : X)) by simp [Prod.smul_mk],
      map_smul,smul_smul,hAs,hFlow (q z) ⟨hz.1,hz.2⟩,smul_smul]

variable [MeasurableSpace M]

/-- The normalized area kernel is actual material area reindexed in time
and multiplied by its two-dimensional spatial Jacobian. -/
public noncomputable def normalizedFlowKernel (μ : Kernel ℝ M) [IsSFiniteKernel μ] : Kernel ℝ M :=
  (μ.comap normalizedFlowTime (by unfold normalizedFlowTime; fun_prop)).withDensity
    (fun u _ ↦ ENNReal.ofReal (normalizedFlowFactor u ^ 2))

public instance instIsSFiniteKernelNormalizedFlowKernel (μ : Kernel ℝ M) [IsSFiniteKernel μ] :
    IsSFiniteKernel (normalizedFlowKernel μ) := by
  unfold normalizedFlowKernel
  exact Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)

public theorem normalizedFlowKernel_apply (μ : Kernel ℝ M) [IsSFiniteKernel μ] (u : ℝ) :
    normalizedFlowKernel μ u = ENNReal.ofReal (normalizedFlowFactor u ^ 2) • μ (normalizedFlowTime u) := by
  unfold normalizedFlowKernel
  rw [Kernel.withDensity_apply _ (show Measurable (fun z : ℝ × M ↦
    ENNReal.ofReal (normalizedFlowFactor z.1 ^ 2)) from by unfold normalizedFlowFactor; fun_prop),
    withDensity_const,Kernel.comap_apply]

/-- Reindexing and normalization give the true Gram area in each chart. -/
public theorem normalizedFlowKernel_restrict_gramArea (μ : Kernel ℝ M) [IsSFiniteKernel μ]
    (u : ℝ) (F : ℝ × M → E) (U : Set M) (V : Set (ℝ × ℝ)) (p : ℝ × ℝ → M) (hp : Measurable p)
    (hμ : (μ (normalizedFlowTime u)).restrict U =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (normalizedFlowTime u,p z)) V)).map p) :
    (normalizedFlowKernel μ u).restrict U =
      (volume.withDensity (coareaAreaDensity (fun z ↦ normalizedFlowPosition F (u,p z)) V)).map p := by
  rw [normalizedFlowKernel_apply]
  simpa only [normalizedFlowPosition,sub_zero] using normalized_gramArea_restrict
    (μ (normalizedFlowTime u)) U V p hp (fun x ↦ F (normalizedFlowTime u,x)) hμ
    (0 : E) (normalizedFlowFactor u)

/-- Material multiplicity and the exact dimension-two weight are preserved
when taking the ambient pushforward of the normalized flow. -/
public theorem map_normalizedFlowKernel [MeasurableSpace E] [BorelSpace E]
    (μ : Kernel ℝ M) [IsSFiniteKernel μ] (F : ℝ × M → E) (hF : Measurable F) (u : ℝ) :
    (normalizedFlowKernel μ u).map (fun x ↦ normalizedFlowPosition F (u,x)) =
      normalizedNegativeArea (fun t ↦ (μ t).map (fun x ↦ F (t,x))) (normalizedFlowTime u) := by
  have hSlice : Measurable (fun x ↦ F (normalizedFlowTime u,x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have ha : Measurable (fun x : E ↦ normalizedFlowFactor u • x) :=
    (continuous_const.smul continuous_id).measurable
  rw [normalizedFlowKernel_apply,normalizedNegativeArea,parabolicAreaRescale_zero,
    ← normalizedFlowFactor_eq_sqrt_inv,dilateAreaMeasure]
  change (ENNReal.ofReal (normalizedFlowFactor u ^ 2) • μ (normalizedFlowTime u)).map
    ((fun x : E ↦ normalizedFlowFactor u • x) ∘ fun x ↦ F (normalizedFlowTime u,x)) = _
  rw [Measure.map_smul _ (ha.comp hSlice).aemeasurable,Measure.map_map ha hSlice]

end LeanGeometry.Ilmanen1995
