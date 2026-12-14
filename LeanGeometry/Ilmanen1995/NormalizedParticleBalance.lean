module

import all LeanGeometry.Ilmanen1995.MaterialParticleDissipation
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import LeanGeometry.Ilmanen1995.GaussianExhaustion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport of the normalized Gaussian in material coordinates

Before integrating in space, split the derivative into two nonnegative
rates. Only the gain from normalization needs an a priori finite bound.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem particle_normalized_gaussian_balance {a b T : ℝ} (hab : a ≤ b) (hb : b < T)
    {X V : ℝ → E} {J : ℝ → ℝ} (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hJ : ∀ t ∈ Icc a b, HasDerivAt J (-(‖V t‖ ^ 2) * J t) t)
    (hJ₀ : ∀ t ∈ Icc a b, 0 ≤ J t) (hV : ContinuousOn V (Icc a b)) :
    let W (s : ℝ) := backwardGaussian 2 T (X s) s
    let L (s : ℝ) := W s * gaussianParticleLoss (T-s) (X s) (V s)
    let B (s : ℝ) := W s / (T-s)
    ENNReal.ofReal (W b) * ENNReal.ofReal (J b) +
        (∫⁻ s in Ioc a b, ENNReal.ofReal (L s) * ENNReal.ofReal (J s)) ≤
      ENNReal.ofReal (W a) * ENNReal.ofReal (J a) +
        (∫⁻ s in Ioc a b, ENNReal.ofReal (B s) * ENNReal.ofReal (J s)) := by
  intro W L B
  have hτ (s : ℝ) (hs : s ∈ Icc a b) : 0 < T-s := sub_pos.mpr (hs.2.trans_lt hb)
  have hw (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ W s := (backwardGaussian_pos 2 (hs.2.trans_lt hb) _).le
  have hl (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ L s :=
    mul_nonneg (hw s hs) (gaussianParticleLoss_nonneg (hτ s hs) _ _)
  have hB (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ B s := div_nonneg (hw s hs) (hτ s hs).le
  have hXc : ContinuousOn X (Icc a b) := fun s hs ↦ (hX s hs).continuousAt.continuousWithinAt
  have hJc : ContinuousOn J (Icc a b) := fun s hs ↦ (hJ s hs).continuousAt.continuousWithinAt
  have hW : ContinuousOn W (Icc a b) := fun s hs ↦
    (hasDerivAt_backwardGaussian_path 2 (hs.2.trans_lt hb) (hX s hs)).continuousAt.continuousWithinAt
  have hLc : ContinuousOn L (Icc a b) := by
    have ht : ContinuousOn (fun s : ℝ ↦ T-s) (Icc a b) := continuousOn_const.sub continuousOn_id
    unfold L gaussianParticleLoss
    exact hW.mul ((((hXc.inner hV).div (continuousOn_const.mul ht)
      (fun s hs ↦ (mul_pos two_pos (hτ s hs)).ne')).add
        ((hXc.norm.pow 2).div (continuousOn_const.mul (ht.pow 2))
          (fun s hs ↦ (mul_pos (by norm_num) (sq_pos_of_pos (hτ s hs))).ne'))).add (hV.norm.pow 2))
  have hBc : ContinuousOn B (Icc a b) :=
    hW.div (continuousOn_const.sub continuousOn_id) (fun s hs ↦ (hτ s hs).ne')
  let D (s : ℝ) := B s * J s - L s * J s
  have hd (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun u ↦ W u * J u) (D s) s := by
    rw [uIcc_of_le hab] at hs
    apply (hasDerivAt_backwardGaussian_mul_area 2 (hs.2.trans_lt hb) (hX s hs)
      (hJ s hs)).congr_deriv
    dsimp only [D, B, L, W, gaussianParticleLoss]
    push_cast
    rw [show 2 / (2 * (T-s)) = (T-s)⁻¹ by rw [div_eq_mul_inv, mul_inv]; ring]
    ring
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
  rw [eL,eB,← ENNReal.ofReal_mul (hw b hb'),← ENNReal.ofReal_mul (hw a ha),
    ← ENNReal.ofReal_add (mul_nonneg (hw b hb') (hJ₀ b hb')) nL,
    ← ENNReal.ofReal_add (mul_nonneg (hw a ha) (hJ₀ a ha)) nB]
  exact ENNReal.ofReal_le_ofReal (by linarith only [he])

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem material_normalized_gaussian_balance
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
    (∫⁻ x, ENNReal.ofReal (W (b,x)) ∂μ b) +
      (∫⁻ s in Ioc a b, ∫⁻ x, ENNReal.ofReal (W (s,x) *
        gaussianParticleLoss (T-s) (F (s,x)-y) (V (s,x))) ∂μ s) ≤
      (∫⁻ x, ENNReal.ofReal (W (a,x)) ∂μ a) +
        (∫⁻ s in Ioc a b, ∫⁻ x, ENNReal.ofReal (W (s,x) / (T-s)) ∂μ s) := by
  intro W
  let L (q : ℝ × M) := W q * gaussianParticleLoss (T-q.1) (F q-y) (V q)
  let B (q : ℝ × M) := W q / (T-q.1)
  have hW : Measurable W := measurable_backwardGaussian_two T (hFM.sub_const y)
  have hL : Measurable L := by unfold L gaussianParticleLoss; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  refine lintegral_gram_balance hI hab hSub c hc p hp F hF μ hμ
    (fun q ↦ ENNReal.ofReal (W q)) (fun q ↦ ENNReal.ofReal (L q))
    (fun q ↦ ENNReal.ofReal (B q)) hW.ennreal_ofReal hL.ennreal_ofReal hB.ennreal_ofReal ?_
  intro i z hz
  let Y (q : ℝ × Plane) := F (q.1,p i q.2)
  have hY (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ 2 Y (s,z) :=
    (hF i (s,z) ⟨hSub hs,hz⟩).contDiffAt ((hI.prod (c i).open_target).mem_nhds ⟨hSub hs,hz⟩)
  have hv (s : ℝ) (hs : s ∈ Icc a b) :
      V (s,p i z) = fderiv ℝ Y (s,z) (1,0) := hV i (s,z) ⟨hs,hz⟩
  refine particle_normalized_gaussian_balance (X := fun s ↦ Y (s,z)-y)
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
