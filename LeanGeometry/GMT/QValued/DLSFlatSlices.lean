module

public import LeanGeometry.GMT.QValued.Sobolev
public import TauCeti.Analysis.Sobolev.Trace.Extension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Order.LiminfLimsup

/-! # A normal-line estimate for the half-space trace

For the scalar trace in De Lellis–Spadaro, Definition 0.7, the vertical
deviation from the trace is controlled by the square root of the height
times an L² function on the boundary. We obtain this bound by approximating
the reflected Sobolev function by test functions. Fatou's lemma keeps the
liminf of the normal-line energies integrable.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Topology TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
local notation "H" => WithLp 2 (ℝ × E)
local notation "Test" => 𝓓((⊤ : Opens H), ℝ)

/-- Energy integrated along a whole normal line. -/
private def flatEnergy (φ : Test) (y : E) : ℝ :=
  ∫ s : ℝ, ‖fderiv ℝ φ (WithLp.toLp 2 (s,y))‖ ^ 2

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem flatEnergy_nonneg (φ : Test) (y : E) :
    0 ≤ flatEnergy φ y :=
  integral_nonneg fun _ => sq_nonneg _

private theorem flatEnergy_integral (φ : Test) :
    Integrable (flatEnergy φ) volume ∧
    (∫ y, flatEnergy φ y) = ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 := by
  let w := W1p.ofTestFunctionₗ volume ⊤ 2 φ
  have he : (fun x => ‖W1p.gradient w x‖ ^ 2) =ᵐ[volume]
      (fun x => ‖fderiv ℝ φ x‖ ^ 2) := by
    have h := gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    simp only [Opens.coe_top,Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    simp only [w,W1p.gradient_ofTestFunctionₗ,hx,norm_gradient_eq_norm_fderiv]
  have h := (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq
  simp only [Opens.coe_top,Measure.restrict_univ] at h
  have hi := h.congr he
  have hp : Integrable (fun z : ℝ × E => ‖fderiv ℝ φ (WithLp.toLp 2 z)‖ ^ 2)
      (volume.prod volume) :=
    ((WithLp.volume_preserving_toLp ℝ E).integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ⟨hp.integral_prod_right,?_⟩
  unfold flatEnergy
  rw [← integral_prod_symm _ hp,← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  simp only [Opens.coe_top,Measure.restrict_univ]
  refine Eq.trans ?_ (integral_congr_ae he.symm)
  simpa only [Measure.volume_eq_prod] using
    (WithLp.volume_preserving_toLp ℝ E).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding (fun x => ‖fderiv ℝ φ x‖ ^ 2)

private theorem flat_integral_bound {t : ℝ} (ht : 0 ≤ t)
    {B : ℝ → ℝ} (hB : MemLp B 2 volume) (hn : ∀ s, 0 ≤ B s) :
    (∫ s in Ioc 0 t, B s) ≤ Real.sqrt t * Real.sqrt (∫ s, (B s)^2) := by
  have hs : MemLp B (ENNReal.ofReal 2) (volume.restrict (Ioc 0 t)) := by
    simpa using hB.restrict (s := Ioc 0 t)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun _ : ℝ => (1 : ℝ)) (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall hn) (memLp_const _) hs
  simp only [one_mul,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,setIntegral_const,
    smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le ht,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (setIntegral_le_integral hB.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _))) (Real.sqrt_nonneg _))

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem flat_test_bound (φ : Test) (y : E) {t : ℝ} (ht : 0 ≤ t) :
    |φ (WithLp.toLp 2 (t,y)) - φ (WithLp.toLp 2 (0,y))| ≤
      Real.sqrt t * Real.sqrt (flatEnergy φ y) := by
  let γ (s : ℝ) := WithLp.toLp 2 (s,y)
  let B (s : ℝ) := ‖fderiv ℝ φ (γ s)‖
  have hc : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have he : IsClosedEmbedding γ :=
    (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
      (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))
  have hB : MemLp B 2 volume :=
    (((hc.continuous_fderiv one_ne_zero).comp he.continuous).memLp_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv ℝ).comp_isClosedEmbedding he)).norm
  let V : H := WithLp.toLp 2 (1,0)
  let d (s : ℝ) := fderiv ℝ φ (γ s) V
  have hd (s : ℝ) : HasDerivAt (φ ∘ γ) (d s) s := by
    have hp : HasDerivAt γ V s :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    exact (hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hp
  have hdc : Continuous d :=
    ((hc.continuous_fderiv one_ne_zero).comp he.continuous).clm_apply continuous_const
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hdc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht] at hid
  change |(φ ∘ γ) t - (φ ∘ γ) 0| ≤ _
  rw [← hid,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine le_trans ?_ (flat_integral_bound ht hB (fun s => norm_nonneg (fderiv ℝ φ (γ s))))
  apply integral_mono (hdc.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hB.restrict (s := Ioc 0 t)).integrable (by norm_num))
  intro s
  simpa only [V,WithLp.norm_toLp_fst,norm_one,mul_one] using
    (fderiv ℝ φ (γ s)).le_opNorm V

private theorem flat_lim_bound (φ : ℕ → Test)
    {w : W1p (volume : Measure H) ⊤ 2}
    (hw : Tendsto (fun k => W1p.ofTestFunctionₗ volume ⊤ 2 (φ k)) atTop (𝓝 w)) :
    ∃ F : E → ℝ, MemLp F 2 volume ∧ ∀ᵐ y ∂volume,
      ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
        Tendsto (fun k => Real.sqrt (flatEnergy (φ (σ k)) y)) atTop (𝓝 (F y)) := by
  let A (k : ℕ) (y : E) := ENNReal.ofReal (flatEnergy (φ k) y)
  let B (y : E) := liminf (fun k => A k y) atTop
  have ha (k : ℕ) : AEMeasurable (A k) volume :=
    (flatEnergy_integral (φ k)).1.aemeasurable.ennreal_ofReal
  have hb : AEMeasurable B volume := AEMeasurable.liminf ha
  have hgrad := ((W1p.gradientL.continuous.tendsto w).comp hw).norm.pow 2
  have hint : Tendsto (fun k => ∫⁻ y, A k y) atTop (𝓝 (ENNReal.ofReal (‖W1p.gradientL w‖ ^ 2))) := by
    refine (ENNReal.tendsto_ofReal hgrad).congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply,W1p.gradientL_apply,← (flatEnergy_integral (φ k)).2]
    exact ofReal_integral_eq_lintegral_ofReal (flatEnergy_integral (φ k)).1
      (Eventually.of_forall (flatEnergy_nonneg _))
  have hfin : (∫⁻ y, B y) ≠ ∞ :=
    ne_of_lt ((lintegral_liminf_le' (u := atTop) ha).trans_lt
      (hint.liminf_eq.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨fun y => Real.sqrt (B y).toReal,?_,?_⟩
  · apply (memLp_two_iff_integrable_sq hb.ennreal_toReal.sqrt.aestronglyMeasurable).mpr
    simp only [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact integrable_toReal_of_lintegral_ne_top hb hfin
  · filter_upwards [ae_lt_top' hb hfin] with y hy
    obtain ⟨σ,hsub,hσ⟩ := exists_seq_tendsto_liminf (u := fun k => A k y) (f := atTop)
    refine ⟨σ,hσ,?_⟩
    have hreal := ((ENNReal.tendsto_toReal hy.ne).comp hsub).sqrt
    simpa only [A, Function.comp_apply, ENNReal.toReal_ofReal (flatEnergy_nonneg _ _)] using hreal


set_option maxHeartbeats 500000 in
private theorem flat_approximation (w : W1p (volume : Measure H) ⊤ 2) :
    ∃ φ : ℕ → Test,
      Tendsto (fun k => W1p.ofTestFunctionₗ volume ⊤ 2 (φ k)) atTop (𝓝 w) ∧
      (∀ᵐ z ∂volume, Tendsto (fun k => φ k z) atTop (𝓝 (W1p.valueL w z))) ∧
      ∀ᵐ y ∂volume, Tendsto (fun k => φ k (WithLp.toLp 2 (0,y)))
        atTop (𝓝 (W1p.hyperplaneTrace (by norm_num) 0 w y)) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (by simp) w)
  choose ψ hψ using hu
  obtain ⟨σ,hσ,hv⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W1p.valueL.continuous.tendsto w).comp ht)).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((W1p.hyperplaneTrace (by norm_num) 0).continuous.tendsto w).comp
      (ht.comp hσ.tendsto_atTop))).exists_seq_tendsto_ae
  let φ (k : ℕ) := ψ (σ (τ k))
  have hφ (k : ℕ) : W1p.ofTestFunctionₗ volume ⊤ 2 (φ k) = u (σ (τ k)) := hψ _
  refine ⟨φ,?_,?_,?_⟩
  · simp only [hφ]
    exact (ht.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop
  · have he (k : ℕ) : (W1p.valueL (u (σ (τ k))) : H → ℝ) =ᵐ[volume] φ k := by
      rw [← hφ k,W1p.valueL_apply,W1p.value_ofTestFunctionₗ]
      have h := testFunctionLp_apply_ae (mu := volume) 2 (φ k)
      simp only [Opens.coe_top,Measure.restrict_univ] at h
      exact h
    simp only [Opens.coe_top,Measure.restrict_univ] at hv
    filter_upwards [hv,ae_all_iff.mpr he] with z hz hz'
    exact (hz.comp hτ.tendsto_atTop).congr' (Eventually.of_forall hz')
  · filter_upwards [ha,ae_all_iff.mpr (fun k =>
      W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) (by norm_num) 0 (φ k))]
      with y hy hy'
    apply hy.congr'
    refine Eventually.of_forall fun k => ?_
    simp only [hφ] at hy'
    exact hy' k

private theorem flat_ae_snd {p : E → Prop} (h : ∀ᵐ y ∂volume, p y) :
    ∀ᵐ z : H ∂volume, p z.ofLp.2 := by
  have hp : ∀ᵐ z : ℝ × E ∂volume, p z.2 := Measure.quasiMeasurePreserving_snd.ae h
  exact (WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae hp

/-- For a half-space Sobolev function there is a single square-integrable
envelope on the boundary for its vertical deviation from the trace divided
by the square root of the height. -/
private theorem halfSpace_slices (w : W1p volume (normalHalfSpace (E := E) 0) 2) :
    ∃ F : E → ℝ, MemLp F 2 volume ∧
      ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := E) 0 : Set H),
        |W1p.valueL w z - W1p.halfSpaceTrace (by norm_num) 0 w z.ofLp.2| ≤
          Real.sqrt z.ofLp.1 * F z.ofLp.2 := by
  let U := normalHalfSpace (E := E) 0
  let v := W1p.extendByReflectionL 0 w
  obtain ⟨φ,hφ,hv,ha⟩ := flat_approximation v
  obtain ⟨F,hF,hlim⟩ := flat_lim_bound φ hφ
  have he : (W1p.valueL w : H → ℝ) =ᵐ[volume.restrict (U : Set H)] W1p.valueL v := by
    have h := W1p.value_restrictL_ae (le_top (a := U)) v
    simp only [v,U,W1p.restrictL_extendByReflectionL] at h
    simpa only [W1p.valueL_apply] using h
  refine ⟨F,hF,?_⟩
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet,he,ae_restrict_of_ae hv,
    ae_restrict_of_ae (flat_ae_snd ha),ae_restrict_of_ae (flat_ae_snd hlim)]
    with z hz hez hvz haz hlimz
  obtain ⟨σ,hσ,hsub⟩ := hlimz
  rw [hez,W1p.halfSpaceTrace_apply]
  have h₁ := ((hvz.sub haz).abs).comp hσ
  have h₂ := hsub.const_mul (Real.sqrt z.ofLp.1)
  apply le_of_tendsto_of_tendsto h₁ h₂
  exact Eventually.of_forall fun k =>
    flat_test_bound (φ (σ k)) z.ofLp.2 (mem_normalHalfSpace 0 z |>.mp hz).le

/-- Sobolev functions on a Euclidean half-space approach their trace along
almost every normal line with a square-integrable Hölder bound. -/
theorem dls_flat_slices {n : ℕ} (w : W1p volume (normalHalfSpace (E := Source n) 0) 2) :
    ∃ F : Source n → ℝ, MemLp F 2 volume ∧
      ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := Source n) 0 : Set (WithLp 2 (ℝ × Source n))),
        |W1p.valueL w z - W1p.halfSpaceTrace (by norm_num) 0 w z.ofLp.2| ≤
          Real.sqrt z.ofLp.1 * F z.ofLp.2 :=
  halfSpace_slices w

end LeanGeometry.QValued
