module

import all LeanGeometry.Ilmanen1995.NativeFlowCharts
import all LeanGeometry.Ilmanen1995.MaterialParticleDissipation
import LeanGeometry.Ilmanen1995.NativeIntegralCurvature
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # The initial Gaussian mass on a half-open smooth flow

Pull the chart back by `v ↦ v²` to obtain continuity of the spatial Gram
density at time zero. Apply the particle inequality only in the original
time variable at strictly positive times. This avoids both a negative-time
extension of the immersion and any assumption on a time-zero derivative.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Huisken1990 Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem continuousAt_squared_time_mass (Y : ℝ × Plane → E) (z : Plane)
    (hY : ContDiffAt ℝ 2 Y (0,z)) (y : E) {T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun v ↦ backwardGaussian 0 T (Y (v,z)-y) (v^2) *
      Real.sqrt (chartMetric Y frame (v,z)).det) 0 := by
  have hp : ContinuousAt (fun v : ℝ ↦ (v,z)) 0 :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have hf : ContinuousAt (fun v ↦ Y (v,z)) 0 := hY.continuousAt.comp (f := fun v ↦ (v,z)) hp
  have hw : ContinuousAt (fun v ↦ backwardGaussian 0 T (Y (v,z)-y) (v^2)) 0 := by
    simp only [backwardGaussian, Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, one_mul]
    have hd : 4 * (T - (0:ℝ)^2) ≠ 0 := by simpa using mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) hT.ne'
    exact ((((hf.sub continuousAt_const).norm.pow 2).neg).div (by fun_prop) hd).rexp
  have hv (i : Fin 2) :
      ContinuousAt (fun v ↦ fderiv ℝ Y (v,z) (0,frame i)) 0 :=
    ((hY.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).comp (f := fun v ↦ (v,z)) hp
  apply hw.mul
  apply Real.continuous_sqrt.continuousAt.comp
  simp only [Matrix.det_fin_two,chartMetric]
  exact ((hv 0 |>.inner (hv 0)).mul (hv 1 |>.inner (hv 1))).sub
    ((hv 0 |>.inner (hv 1)).mul (hv 1 |>.inner (hv 0)))

variable [FiniteDimensional ℝ E]

private theorem initial_mass_particle_le {t b T : ℝ} (hb : 0 < b) (hbt : b < t) (hT : b < T)
    {U : Set Plane} (hU : IsOpen U) (Y : ℝ × Plane → E)
    (hY : ContDiffOn ℝ 2 Y (Ioo 0 t ×ˢ U))
    (hFrame : ∀ q ∈ Ioo 0 t ×ˢ U,
      LinearIndependent ℝ (fun i ↦ fderiv ℝ Y q (0,frame i)))
    (hVel : ∀ q ∈ Ioo 0 t ×ˢ U, fderiv ℝ Y q (1,0) =
      chartMeanCurvatureVector (fun w ↦ Y (q.1,w)) frame q.2)
    (Z : ℝ × Plane → E) (he : ∀ q, Z q = Y (q.1^2,q.2))
    (hZ : ContDiffOn ℝ 2 Z ({v : ℝ | v^2 < t} ×ˢ U))
    (y : E) {z : Plane} (hz : z ∈ U) :
    let Q (v : ℝ) := backwardGaussian 0 T (Z (v,z)-y) (v^2) *
      Real.sqrt (chartMetric Z frame (v,z)).det
    Q (Real.sqrt b) ≤ Q 0 := by
  intro Q
  have hJ : IsOpen {v : ℝ | v^2 < t} := isOpen_lt (by fun_prop) continuous_const
  have hd (v : ℝ) (hv : v^2 < t) : ContDiffAt ℝ 2 Z (v,z) :=
    hZ.contDiffAt ((hJ.prod hU).mem_nhds ⟨hv,hz⟩)
  let P (s : ℝ) := backwardGaussian 0 T (Y (s,z)-y) s * Real.sqrt (chartMetric Y frame (s,z)).det
  have eq (v : ℝ) (hv : v^2 ∈ Ioo 0 t) : Q v = P (v^2) := by
    have h' := ((hY.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_Ioo.prod hU).mem_nhds (show (v^2,z) ∈ Ioo 0 t ×ˢ U from ⟨hv,hz⟩)))
    dsimp only [P,Q]
    rw [chartArea_eq_surfaceDensity_spatial_slice frame ((hd v hv.2).differentiableAt (by norm_num)),
      chartArea_eq_surfaceDensity_spatial_slice frame h']
    simp only [he]
  have hc : ContinuousAt Q 0 :=
    continuousAt_squared_time_mass Z z (hd 0 (by simpa using hb.trans hbt)) y (hb.trans hT)
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT (Real.sqrt_pos_of_pos hb)] with v hv
  have hvb := (sq_le_sq₀ hv.1.le (Real.sqrt_nonneg b)).mpr hv.2
  rw [Real.sq_sqrt hb.le] at hvb
  have hsub : Icc (v^2) b ⊆ Ioo 0 t :=
    fun _ hs ↦ ⟨(sq_pos_of_pos hv.1).trans_le hs.1, hs.2.trans_lt hbt⟩
  have hpart := (chart_particle_gaussian_dissipation frame y isOpen_Ioo hU hvb hT hsub
    hY hFrame (fun q hq ↦ hVel q ⟨hsub hq.1,hq.2⟩) hz).2
  rw [eq _ (by rw [Real.sq_sqrt hb.le]; exact ⟨hb,hbt⟩),
    Real.sq_sqrt hb.le,eq v (hsub (left_mem_Icc.mpr hvb))]
  refine (le_add_of_nonneg_right ?_).trans hpart
  apply setIntegral_nonneg measurableSet_Ioc
  intro s hs
  have hpos := backwardGaussian_pos 0 (hs.2.trans_lt hT) (Y (s,z)-y)
  positivity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- Integrate the one-sided endpoint comparison. No properness or
positive-time growth estimate is used. -/
private theorem initial_particle_mass_le [Nonempty M] (F : ℝ × M → E)
    {t b T : ℝ} (hb : 0 < b) (hbt : b < t) (hT : b < T)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 t ×ˢ univ))
    (hImm : ∀ s ∈ Ioo 0 t, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hFlow : ∀ s ∈ Ioo 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s) (y : E) :
    (∫⁻ x, ENNReal.ofReal (backwardGaussian 0 T (F (b,x)-y) b) ∂smoothFlowArea F hF b) ≤
      ∫⁻ x, ENNReal.ofReal (backwardGaussian 0 T (F (0,x)-y) 0) ∂smoothFlowArea F hF 0 := by
  classical
  have hInt := hF.mono (prod_mono Ioo_subset_Ico_self (Subset.refl univ))
  obtain ⟨_,center,p,hCover,hChart,_,hp,hInv,hC,hFrame,hVel⟩ :=
    exists_nativeFlowCharts_on F (Ioo 0 t) isOpen_Ioo hInt hImm Subset.rfl hFlow
  let c (i : ℕ) := chartAt Plane (center i)
  let J := {v : ℝ | v^2 < t}
  have hJ : IsOpen J := isOpen_lt (by fun_prop) continuous_const
  have hsub : Icc 0 (Real.sqrt b) ⊆ J := by
    intro v hv
    have h := (sq_le_sq₀ hv.1 (Real.sqrt_nonneg b)).mpr hv.2
    rw [Real.sq_sqrt hb.le] at h
    exact h.trans_lt hbt
  let Z (q : ℝ × M) := F (q.1^2,q.2)
  have hZ (i : ℕ) : ContDiffOn ℝ 2 (fun q : ℝ × Plane ↦ Z (q.1,p i q.2)) (J ×ˢ (c i).target) := by
    have h := contDiffOn_nativeFlowChart F hF (c i) (hChart i) (p i) (hInv i)
    have hk : ContDiff ℝ 2 (fun q : ℝ × Plane ↦ (q.1^2,q.2)) := by fun_prop
    exact h.comp hk.contDiffOn (fun q hq ↦ ⟨⟨sq_nonneg _,hq.1⟩,hq.2⟩)
  let μ (v : ℝ) := smoothFlowArea F hF (v^2)
  have hA (v : ℝ) (hv : v ∈ Icc 0 (Real.sqrt b)) (i : ℕ) :
      (μ v).restrict (c i).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ Z (v,p i z)) (c i).target)).map (p i) :=
    ((smoothFlowArea_spec F hF (show v^2 ∈ Ico 0 t from ⟨sq_nonneg _,hsub hv⟩)) (center i)).trans
      (chartImmersionArea_eq_of_inverse (c i) _ _ (hInv i))
  let G := (Ico 0 t ×ˢ (univ : Set M)).piecewise F (fun _ ↦ 0)
  have hG : Measurable G := hF.continuousOn.measurable_piecewise continuousOn_const
    (measurableSet_Ico.prod MeasurableSet.univ)
  let W (q : ℝ × M) := backwardGaussian 0 T (G (q.1^2,q.2)-y) (q.1^2)
  have hW : Measurable W := by
    simp only [W,backwardGaussian,Nat.cast_zero,zero_div,neg_zero,Real.rpow_zero,one_mul]
    fun_prop
  have hw (v : ℝ) (hv : v ∈ Icc 0 (Real.sqrt b)) (x : M) :
      W (v,x) = backwardGaussian 0 T (Z (v,x)-y) (v^2) := by
    have h : (v^2,x) ∈ Ico 0 t ×ˢ (univ : Set M) := ⟨⟨sq_nonneg _,hsub hv⟩,mem_univ _⟩
    simp only [W,G,piecewise_eq_of_mem _ _ _ h,Z]
  have hv := Real.sqrt_nonneg b
  have h := lintegral_gram_balance hJ hv hsub c hCover p hp Z hZ μ hA
    (fun q ↦ ENNReal.ofReal (W q)) (fun _ ↦ 0) (fun _ ↦ 0) hW.ennreal_ofReal
    measurable_const measurable_const (by
      intro i z hz
      have h := initial_mass_particle_le hb hbt hT (c i).open_target
        (fun q ↦ F (q.1,p i q.2)) (hC i) (hFrame i) (hVel i)
        (fun q ↦ Z (q.1,p i q.2)) (fun _ ↦ rfl) (hZ i) y hz
      have hw₀ (v : ℝ) (h : v ∈ Icc 0 (Real.sqrt b)) :
          0 ≤ W (v,p i z) := by
        rw [hw v h]
        have hh := (sq_le_sq₀ h.1 hv).mpr h.2
        rw [Real.sq_sqrt hb.le] at hh
        exact (backwardGaussian_pos 0 (hh.trans_lt hT) _).le
      simp only [zero_mul,lintegral_zero,add_zero,← ENNReal.ofReal_mul (hw₀ _ (right_mem_Icc.mpr hv)),
        ← ENNReal.ofReal_mul (hw₀ _ (left_mem_Icc.mpr hv))]
      rw [hw _ (right_mem_Icc.mpr hv),
        hw _ (left_mem_Icc.mpr hv)]
      exact ENNReal.ofReal_le_ofReal h)
  simpa only [hw _ (right_mem_Icc.mpr hv),hw _ (left_mem_Icc.mpr hv),
    lintegral_zero,add_zero,Z,μ,Real.sq_sqrt hb.le,zero_pow (by decide : 2 ≠ 0)] using h

end LeanGeometry.Ilmanen1995
