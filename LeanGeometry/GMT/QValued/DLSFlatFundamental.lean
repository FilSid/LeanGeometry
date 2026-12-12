module

public import LeanGeometry.GMT.QValued.DLSFlatAverage
import TauCeti.Analysis.Calculus.Gradient

/-! # A one-dimensional trace formula

The derivative of (t - 1)u(t) integrates to u(0) over the unit interval.
This formula defines a boundary value even for rough jets with merely
integrable normal slices. For a convergent sequence of smooth jets we
obtain pointwise convergence of the traces and the vertical estimate.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Topology TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "H" => WithLp 2 (ℝ × E)
local notation "U" => normalHalfSpace (E := E) 0
local notation "I" => Ioc (0 : ℝ) 1
local notation "Test" => 𝓓((⊤ : Opens H), ℝ)

open scoped RealInnerProductSpace
local notation "V" => (WithLp.toLp 2 ((1 : ℝ),(0 : E)) : H)

/-- The integrated first jet formula for the boundary value. -/
@[expose] def dlsFlatTraceValue (u : H → ℝ) (G : H → H) (y : E) : ℝ :=
  ∫ t in I, u (WithLp.toLp 2 (t,y)) + (t-1) * ⟪G (WithLp.toLp 2 (t,y)),V⟫

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem weighted_pair_bound {t : ℝ} (ht : t ∈ I) (u : ℝ) (g : H) :
    ‖u + (t-1) * ⟪g,V⟫‖ ≤ ‖u‖ + ‖g‖ := by
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_mul]
  have h : ‖t-1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  apply (mul_le_of_le_one_left (norm_nonneg _) h).trans
  simpa only [WithLp.norm_toLp_fst,norm_one,mul_one] using norm_inner_le_norm g V

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem weighted_integrable {f : ℝ → ℝ} {G : ℝ → H}
    (hf : IntegrableOn f I volume) (hg : IntegrableOn G I volume) :
    IntegrableOn (fun t => f t + (t-1) * ⟪G t,V⟫) I volume := by
  apply (hf.norm.add hg.norm).mono' (hf.aestronglyMeasurable.add
    (((continuous_id.sub continuous_const).aestronglyMeasurable).mul
      (hg.aestronglyMeasurable.inner aestronglyMeasurable_const)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using weighted_pair_bound ht _ _

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Control the boundary value by two unit-segment averages. -/
theorem dls_flat_value_bound (u : H → ℝ) (G : H → H) (y : E)
    (hu : IntegrableOn (fun t => u (WithLp.toLp 2 (t,y))) I volume)
    (hg : IntegrableOn (fun t => G (WithLp.toLp 2 (t,y))) I volume) :
    ‖dlsFlatTraceValue u G y‖ ≤ dlsFlatAverage u y + dlsFlatAverage G y := by
  unfold dlsFlatTraceValue dlsFlatAverage
  rw [← integral_add hu.norm hg.norm]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (weighted_integrable hu hg).norm (hu.norm.add hg.norm)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using weighted_pair_bound ht _ _

omit [MeasurableSpace E] [BorelSpace E] in
private theorem smooth_line (φ : Test) (y : E) :
    Continuous (fun t : ℝ => ∇ (φ : H → ℝ) (WithLp.toLp 2 (t,y))) ∧
    ∀ t, HasDerivAt (fun s : ℝ => φ (WithLp.toLp 2 (s,y)))
      ⟪∇ (φ : H → ℝ) (WithLp.toLp 2 (t,y)),V⟫ t := by
  let γ (s : ℝ) := WithLp.toLp 2 (s,y)
  have hc : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have hγ : Continuous γ :=
    (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨((hc.gradient_right (m := 0) (by simp)).continuous.comp hγ),fun s => ?_⟩
  have hp : HasDerivAt γ V s :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  rw [inner_gradient_left]
  exact (hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hp

omit [MeasurableSpace E] [BorelSpace E] in
private theorem smooth_trace (φ : Test) (y : E) :
    dlsFlatTraceValue (φ : H → ℝ) (∇ (φ : H → ℝ)) y = φ (WithLp.toLp 2 (0,y)) := by
  obtain ⟨hc,hd⟩ := smooth_line φ y
  let f := fun t : ℝ => φ (WithLp.toLp 2 (t,y))
  let d := fun t : ℝ => ⟪∇ (φ : H → ℝ) (WithLp.toLp 2 (t,y)),V⟫
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hdc : Continuous d := hc.inner continuous_const
  have hder (t : ℝ) : HasDerivAt (fun s => (s-1) * f s) (f t + (t-1)*d t) t := by
    simpa only [one_mul,Pi.mul_def,f,d] using! (((hasDerivAt_id' t).sub_const 1).mul (hd t))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    ((hf.add ((continuous_id.sub continuous_const).mul hdc)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  simpa only [sub_self,zero_mul,zero_sub,neg_mul,one_mul,neg_neg,dlsFlatTraceValue,f,d] using! h

omit [MeasurableSpace E] [BorelSpace E] in
/-- The smooth trace differs from the integrated rough jet by at most
the two average errors in the value and gradient. -/
theorem dls_flat_test_error (φ : Test) (u : H → ℝ) (G : H → H) (y : E)
    (hu : IntegrableOn (fun t => u (WithLp.toLp 2 (t,y))) I volume)
    (hg : IntegrableOn (fun t => G (WithLp.toLp 2 (t,y))) I volume) :
    ‖φ (WithLp.toLp 2 (0,y)) - dlsFlatTraceValue u G y‖ ≤
      dlsFlatAverage ((φ : H → ℝ) - u) y + dlsFlatAverage (∇ (φ : H → ℝ) - G) y := by
  obtain ⟨hc,hd⟩ := smooth_line φ y
  have hf := (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).integrableOn_Icc
    (a := 0) (b := 1) (μ := volume) |>.mono_set Ioc_subset_Icc_self
  have hi := hc.integrableOn_Icc (a := 0) (b := 1) (μ := volume) |>.mono_set Ioc_subset_Icc_self
  have he : φ (WithLp.toLp 2 (0,y)) - dlsFlatTraceValue u G y =
      dlsFlatTraceValue ((φ : H → ℝ) - u) (∇ (φ : H → ℝ) - G) y := by
    rw [← smooth_trace φ y]
    unfold dlsFlatTraceValue
    rw [← integral_sub (weighted_integrable hf hi) (weighted_integrable hu hg)]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Pi.sub_apply,inner_sub_left]
    ring
  rw [he]
  exact dls_flat_value_bound _ _ _ (hf.sub hu) (hi.sub hg)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The fundamental theorem of calculus, with the error in the
gradient estimated on the full unit segment. -/
theorem dls_flat_test_vertical (φ : Test) (G : H → H) (y : E)
    (hg : IntegrableOn (fun s => G (WithLp.toLp 2 (s,y))) I volume)
    {t : ℝ} (ht : t ∈ I) :
    |φ (WithLp.toLp 2 (t,y)) - φ (WithLp.toLp 2 (0,y))| ≤
      (∫ s in Ioc 0 t, ‖G (WithLp.toLp 2 (s,y))‖) +
        dlsFlatAverage (∇ (φ : H → ℝ) - G) y := by
  obtain ⟨hc,hd⟩ := smooth_line φ y
  have hdc : Continuous (fun s : ℝ => ⟪∇ (φ : H → ℝ) (WithLp.toLp 2 (s,y)),V⟫) :=
    hc.inner continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hdc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht.1.le] at he
  rw [← he,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi := hc.integrableOn_Icc (a := 0) (b := 1) (μ := volume) |>.mono_set Ioc_subset_Icc_self
  have hsub : Ioc 0 t ⊆ I := Ioc_subset_Ioc_right ht.2
  have herr := (hi.sub hg).norm
  apply le_trans _ (add_le_add_right (setIntegral_mono_set herr
    (.of_forall fun _ => norm_nonneg _) hsub.eventuallySubset) _)
  erw [← integral_add (IntegrableOn.mono_set hg.norm hsub) (IntegrableOn.mono_set herr hsub)]
  apply integral_mono (hdc.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((IntegrableOn.mono_set hg.norm hsub).add (IntegrableOn.mono_set herr hsub))
  intro s
  apply (norm_inner_le_norm (𝕜 := ℝ) _ V).trans
  rw [WithLp.norm_toLp_fst,norm_one,mul_one]
  simp only [Pi.sub_apply]
  exact (norm_le_norm_sub_add _ _).trans_eq (add_comm _ _)

end LeanGeometry.QValued
