module

import all LeanGeometry.Ilmanen1995.GaussianTestCorrection
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianFlux
import all LeanGeometry.Ilmanen1995.MaterialParticleDissipation
import LeanGeometry.Ilmanen1995.GaussianExhaustion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating perturbed Gaussian tests in time via individual particles -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasDerivAt_rescaled_particle {X : ℝ → E} {s T : ℝ} {v : E}
    (hs : s < T) (hX : HasDerivAt X v s) :
    HasDerivAt (fun r ↦ (Real.sqrt (T-r))⁻¹ • X r)
      ((Real.sqrt (T-s))⁻¹ • (v + (2*(T-s))⁻¹ • X s)) s := by
  have ht := sub_pos.mpr hs
  have hp := Real.sqrt_pos.mpr ht
  have hf := ((Real.hasDerivAt_sqrt ht.ne').comp s ((hasDerivAt_id s).const_sub T))
  have hd := (hf.inv (by exact hp.ne')).smul hX
  apply hd.congr_deriv
  simp only [Pi.inv_apply,Function.comp_apply,smul_add,smul_smul,Real.sq_sqrt ht.le]
  congr 2
  field_simp

private theorem GaussianAdmissible.particle_deriv
    {f : E → ℝ} {c K ε : ℝ} (h : GaussianAdmissible f c K ε)
    {X : ℝ → E} {s T : ℝ} {v : E} {J : ℝ → ℝ} (hs : s < T)
    (hX : HasDerivAt X v s) (hJ : HasDerivAt J (-(‖v‖^2)*J s) s) :
    let W (t : ℝ) := backwardGaussian 2 T (X t) t
    let A (t : ℝ) := W t * (c + f ((Real.sqrt (T-t))⁻¹ • X t))
    let L := W s * perturbedLoss f c K (T-s) (X s) v
    HasDerivAt (fun t ↦ A t * J t) (K * (W s/(T-s)) * J s - L * J s) s := by
  intro W A L
  let x := (Real.sqrt (T-s))⁻¹ • X s
  have hd := ((h.1.differentiable_one x).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_rescaled_particle hs hX)).const_add c
  have hw := hasDerivAt_backwardGaussian_mul_area 2 hs hX hJ
  have he : (fun t ↦ A t * J t) =
      fun t ↦ W t * J t * (c + f ((Real.sqrt (T-t))⁻¹ • X t)) := by
    funext t
    unfold A
    ring
  rw [he]
  apply (hw.mul hd).congr_deriv
  dsimp only [Function.comp_apply,id_eq,W,A,L,x,perturbedLoss,gaussianParticleLoss]
  simp only [map_smul,smul_eq_mul]
  push_cast
  rw [show 2 / (2 * (T-s)) = (T-s)⁻¹ by rw [div_eq_mul_inv, mul_inv]; ring]
  ring

private theorem GaussianAdmissible.particle_balance
    {f : E → ℝ} {c K ε : ℝ} (h : GaussianAdmissible f c K ε)
    {a b T : ℝ} (hab : a ≤ b) (hb : b < T)
    {X V : ℝ → E} {J : ℝ → ℝ} (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hJ : ∀ t ∈ Icc a b, HasDerivAt J (-(‖V t‖ ^ 2) * J t) t)
    (hJ₀ : ∀ t ∈ Icc a b, 0 ≤ J t) (hV : ContinuousOn V (Icc a b)) :
    let W (s : ℝ) := backwardGaussian 2 T (X s) s
    let A (s : ℝ) := W s * (c + f ((Real.sqrt (T-s))⁻¹ • X s))
    let L (s : ℝ) := W s * perturbedLoss f c K (T-s) (X s) (V s)
    let B (s : ℝ) := K * (W s / (T-s))
    ENNReal.ofReal (A b) * ENNReal.ofReal (J b) +
        (∫⁻ s in Ioc a b, ENNReal.ofReal (L s) * ENNReal.ofReal (J s)) ≤
      ENNReal.ofReal (A a) * ENNReal.ofReal (J a) +
        (∫⁻ s in Ioc a b, ENNReal.ofReal (B s) * ENNReal.ofReal (J s)) := by
  intro W A L B
  have hτ (s : ℝ) (hs : s ∈ Icc a b) : 0 < T-s := sub_pos.mpr (hs.2.trans_lt hb)
  have hw (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ W s := (backwardGaussian_pos 2 (hs.2.trans_lt hb) _).le
  have ha₀ (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ A s :=
    mul_nonneg (hw _ hs) (zero_le_one.trans (h.2.2.2 _).1)
  have hl (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ L s :=
    mul_nonneg (hw s hs) ((gaussianParticleLoss_nonneg (hτ s hs) _ _).trans (h.loss_le _ _ (hτ s hs)))
  have hB (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ B s :=
    mul_nonneg h.constants.2 (div_nonneg (hw s hs) (hτ s hs).le)
  have hXc : ContinuousOn X (Icc a b) := fun s hs ↦ (hX s hs).continuousAt.continuousWithinAt
  have hJc : ContinuousOn J (Icc a b) := fun s hs ↦ (hJ s hs).continuousAt.continuousWithinAt
  have hW : ContinuousOn W (Icc a b) := fun s hs ↦
    (hasDerivAt_backwardGaussian_path 2 (hs.2.trans_lt hb) (hX s hs)).continuousAt.continuousWithinAt
  have hLc : ContinuousOn L (Icc a b) := by
    have hf := h.1.continuous
    have hd := h.1.continuous_fderiv one_ne_zero
    have ht : ContinuousOn (fun s : ℝ ↦ T-s) (Icc a b) := continuousOn_const.sub continuousOn_id
    have h₁ (s : ℝ) (hs : s ∈ Icc a b) := (hτ s hs).ne'
    have h₂ (s : ℝ) (hs : s ∈ Icc a b) := (Real.sqrt_pos.mpr (hτ s hs)).ne'
    have h₃ (s : ℝ) (hs : s ∈ Icc a b) := (mul_pos two_pos (hτ s hs)).ne'
    have h₄ (s : ℝ) (hs : s ∈ Icc a b) :=
      (mul_pos (by norm_num : (0:ℝ) < 4) (sq_pos_of_pos (hτ s hs))).ne'
    have hx := (ht.sqrt.inv₀ h₂).smul hXc
    have ha := continuousOn_const (c := c) |>.add (hf.comp_continuousOn hx)
    have hv := hV.add (((continuousOn_const.mul ht).inv₀ h₃).smul hXc)
    have hG : ContinuousOn (fun s ↦ gaussianParticleLoss (T-s) (X s) (V s)) (Icc a b) :=
      (((hXc.inner hV).div (continuousOn_const.mul ht) h₃).add
        ((hXc.norm.pow 2).div (continuousOn_const.mul (ht.pow 2)) h₄)).add (hV.norm.pow 2)
    exact hW.mul ((((continuousOn_const.sub ha).div ht h₁).add (ha.mul hG)).sub
      (((hd.comp_continuousOn hx).clm_apply hv).div ht.sqrt h₂))
  have hBc : ContinuousOn B (Icc a b) :=
    continuousOn_const.mul (hW.div (continuousOn_const.sub continuousOn_id)
      (fun s hs ↦ (hτ s hs).ne'))
  let D (s : ℝ) := B s * J s - L s * J s
  have hd (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun u ↦ A u * J u) (D s) s := by
    rw [uIcc_of_le hab] at hs
    exact h.particle_deriv (hs.2.trans_lt hb) (hX s hs) (hJ s hs)
  have hiB : IntegrableOn (fun s ↦ B s * J s) (Ioc a b) :=
    (hBc.mul hJc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hiL : IntegrableOn (fun s ↦ L s * J s) (Ioc a b) :=
    (hLc.mul hJc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi : IntervalIntegrable D volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hiB.sub hiL)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_of_le hab] at he
  dsimp only [D] at he
  rw [integral_sub hiB hiL] at he
  have hrate (f : ℝ → ℝ) (hf : ∀ s ∈ Icc a b, 0 ≤ f s)
      (hi : IntegrableOn (fun s ↦ f s * J s) (Ioc a b)) :
      (∫⁻ s in Ioc a b, ENNReal.ofReal (f s) * ENNReal.ofReal (J s)) =
        ENNReal.ofReal (∫ s in Ioc a b, f s * J s) ∧ 0 ≤ ∫ s in Ioc a b, f s * J s := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun s ↦ f s * J s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (hf s (Ioc_subset_Icc_self hs)) (hJ₀ s (Ioc_subset_Icc_self hs))
    refine ⟨?_,integral_nonneg_of_ae hn⟩
    rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      (ENNReal.ofReal_mul (hf s (Ioc_subset_Icc_self hs))).symm
  have ha := left_mem_Icc.mpr hab
  have hb' := right_mem_Icc.mpr hab
  obtain ⟨eL,nL⟩ := hrate L hl hiL
  obtain ⟨eB,nB⟩ := hrate B hB hiB
  rw [eL,eB,← ENNReal.ofReal_mul (ha₀ b hb'),← ENNReal.ofReal_mul (ha₀ a ha),
    ← ENNReal.ofReal_add (mul_nonneg (ha₀ b hb') (hJ₀ b hb')) nL,
    ← ENNReal.ofReal_add (mul_nonneg (ha₀ a ha) (hJ₀ a ha)) nB]
  exact ENNReal.ofReal_le_ofReal (by linarith only [he])
local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem GaussianAdmissible.material_balance
    {f : E → ℝ} {c₀ K ε : ℝ} (h : GaussianAdmissible f c₀ K ε)
    {a b T : ℝ} {I : Set ℝ} (hI : IsOpen I) (hab : a ≤ b) (hb : b < T) (hSub : Icc a b ⊆ I)
    (c : ℕ → OpenPartialHomeomorph M Plane) (hc : ⋃ i, (c i).source = univ)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (F V : ℝ × M → E) (hFM : Measurable F) (hVM : Measurable V)
    (hF : ∀ i, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p i z.2)) (I ×ˢ (c i).target))
    (hImm : ∀ i z, z ∈ I ×ˢ (c i).target →
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (fun q : ℝ × Plane ↦ F (q.1,p i q.2)) z (0,frame j)))
    (hV : ∀ i z, z ∈ Icc a b ×ˢ (c i).target →
      V (z.1,p i z.2) = fderiv ℝ (fun q : ℝ × Plane ↦ F (q.1,p i q.2)) z (1,0))
    (hFlow : ∀ i z, z ∈ Icc a b ×ˢ (c i).target →
      V (z.1,p i z.2) = chartMeanCurvatureVector (fun v ↦ F (z.1,p i v)) frame z.2)
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Icc a b, ∀ i, (μ s).restrict (c i).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p i z)) (c i).target)).map (p i))
    (y : E) :
    let W (q : ℝ × M) := backwardGaussian 2 T (F q-y) q.1
    let A (q : ℝ × M) := W q * (c₀ + f ((Real.sqrt (T-q.1))⁻¹ • (F q-y)))
    (∫⁻ x, ENNReal.ofReal (A (b,x)) ∂μ b) +
      (∫⁻ s in Ioc a b, ∫⁻ x, ENNReal.ofReal (W (s,x) *
        perturbedLoss f c₀ K (T-s) (F (s,x)-y) (V (s,x))) ∂μ s) ≤
      (∫⁻ x, ENNReal.ofReal (A (a,x)) ∂μ a) +
        (∫⁻ s in Ioc a b, ∫⁻ x, ENNReal.ofReal (K * (W (s,x) / (T-s))) ∂μ s) := by
  intro W A
  let L (q : ℝ × M) := W q * perturbedLoss f c₀ K (T-q.1) (F q-y) (V q)
  let B (q : ℝ × M) := K * (W q / (T-q.1))
  have hW : Measurable W := measurable_backwardGaussian_two T (hFM.sub_const y)
  have hf := h.1.continuous
  have hd := h.1.continuous_fderiv one_ne_zero
  have hA : Measurable A := by unfold A; fun_prop
  have hL : Measurable L := by unfold L perturbedLoss gaussianParticleLoss; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  refine lintegral_gram_balance hI hab hSub c hc p hp F hF μ hμ
    (fun q ↦ ENNReal.ofReal (A q)) (fun q ↦ ENNReal.ofReal (L q))
    (fun q ↦ ENNReal.ofReal (B q)) hA.ennreal_ofReal hL.ennreal_ofReal hB.ennreal_ofReal ?_
  intro i z hz
  let Y (q : ℝ × Plane) := F (q.1,p i q.2)
  have hY (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ 2 Y (s,z) :=
    (hF i (s,z) ⟨hSub hs,hz⟩).contDiffAt ((hI.prod (c i).open_target).mem_nhds ⟨hSub hs,hz⟩)
  have hv (s : ℝ) (hs : s ∈ Icc a b) :
      V (s,p i z) = fderiv ℝ Y (s,z) (1,0) := hV i (s,z) ⟨hs,hz⟩
  refine h.particle_balance (X := fun s ↦ Y (s,z)-y)
    (V := fun s ↦ V (s,p i z)) (J := fun s ↦ Real.sqrt (chartMetric Y frame (s,z)).det)
    hab hb ?_ ?_ (fun _ _ ↦ Real.sqrt_nonneg _) ?_
  · intro s hs
    rw [hv s hs]
    have hLine : HasDerivAt (fun r : ℝ ↦ (r,z)) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    exact (((hY s hs).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      s hLine).sub_const y
  · intro s hs
    have he : ∀ᶠ w in 𝓝 z, fderiv ℝ Y (s,w) (1,0) =
        chartMeanCurvatureVector (fun u ↦ Y (s,u)) frame w :=
      ((c i).open_target.eventually_mem hz).mono fun w hw ↦
        (hV i (s,w) ⟨hs,hw⟩).symm.trans (hFlow i (s,w) ⟨hs,hw⟩)
    rw [hv s hs,he.self_of_nhds]
    exact hasDerivAt_chartArea_of_vector_mcf frame (hY s hs) (hImm i (s,z) ⟨hSub hs,hz⟩) he
  · refine ContinuousOn.congr (f := fun s ↦ fderiv ℝ Y (s,z) (1,0)) ?_ hv
    intro s hs
    have hCont : ContinuousAt (fun q ↦ fderiv ℝ Y q (1,0)) (s,z) :=
      ((hY s hs).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact (hCont.comp (f := fun r ↦ (r,z))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

end LeanGeometry.Ilmanen1995
