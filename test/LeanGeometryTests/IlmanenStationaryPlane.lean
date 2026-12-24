module

import LeanGeometry.Ilmanen1995.SlicewiseDefectSelection
import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # A noncompact stationary plane, without a flow outside the window -/

namespace LeanGeometry.Ilmanen1995.StaticPlane

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

private noncomputable def L : Plane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
local notation "e₂" => (![(1,0), (0,1)] : Fin 2 → Plane)

-- Set the map to zero off the time domain. At nonzero material points
-- this representative is discontinuous at both endpoints.
private noncomputable def X (q : ℝ × Plane) : ℂ :=
  if q.1 ∈ Ico (0:ℝ) 1 then L q.2 else 0

private theorem slice (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
    (fun x ↦ X (s,x)) = L := funext fun _ ↦ ite_eq_left hs

private theorem smooth : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, ℂ) ∞ X (Ico 0 1 ×ˢ univ) := by
  have h : ContMDiff ((IR).prod IP) 𝓘(ℝ, ℂ) ∞ (L ∘ Prod.snd) :=
    L.contDiff.contMDiff.comp (contMDiff_snd (M := ℝ) (N := Plane) (I := IR) (J := IP))
  exact h.contMDiffOn.congr fun _ hq ↦ ite_eq_left hq.1

private theorem immersed (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (x : Plane) :
    Injective (mfderiv IP 𝓘(ℝ, ℂ) (fun w ↦ X (s,w)) x) := by
  rw [slice s hs, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  exact L.injective

private theorem proper (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
    IsProperMap (fun x ↦ X (s,x)) := by
  rw [slice s hs]
  exact L.toHomeomorph.isProperMap

private theorem flow (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (x : Plane) :
    HasDerivAt (fun u ↦ X (u,x)) (materialImmersionMeanCurvature (fun w ↦ X (s,w)) x) s := by
  rw [slice s (Ioo_subset_Ico_self hs)]
  have hH : materialImmersionMeanCurvature L x = 0 := by
    change chartMeanCurvatureVector L e₂ x = 0
    have hD : fderiv ℝ L = fun _ ↦ L.toContinuousLinearMap :=
      funext fun _ ↦ L.hasFDerivAt.fderiv
    simp [chartMeanCurvatureVector,hD]
  rw [hH]
  exact (hasDerivAt_const s (L x)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hs).mono fun _ hu ↦ ite_eq_left (Ioo_subset_Ico_self hu))

private theorem area (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : smoothFlowArea X smooth s = volume := by
  have h := smoothFlowArea_spec X smooth hs (0 : Plane)
  rw [slice s hs] at h
  have he : (fun i ↦ L (e₂ i)) = ⇑Complex.orthonormalBasisOneI := by
    rw [Complex.coe_orthonormalBasisOneI]
    apply funext
    rw [Fin.forall_fin_two]
    simp [L,Complex.equivRealProdCLM_symm_apply]
  have hd (z : Plane) : surfaceDensity L e₂ z = 1 := by
    simp only [surfaceDensity,L.hasFDerivAt.fderiv,ContinuousLinearEquiv.coe_coe,he,
      Matrix.gram_eq_one_iff_orthonormal.mpr Complex.orthonormalBasisOneI.orthonormal,
      Matrix.det_one,Real.sqrt_one]
  change (smoothFlowArea X smooth s).restrict univ =
    ((volume.restrict univ).withDensity (fun z ↦ ENNReal.ofReal (surfaceDensity L e₂ z))).map id at h
  simpa only [Measure.restrict_univ,hd,ENNReal.ofReal_one,← Pi.one_def,withDensity_one,
    Measure.map_id] using h

private theorem ratio (q : ℝ) (hq : 0 < q) :
    smoothFlowArea X smooth 0 ((fun x ↦ X (0,x)) ⁻¹' Metric.ball 0 q) =
      ENNReal.ofReal (1 * Real.pi * q ^ 2) := by
  have h : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  rw [area 0 h,slice 0 h,one_mul]
  have hV : volume (L ⁻¹' Metric.ball 0 q) = volume (Metric.ball (0:ℂ) q) :=
    (Complex.volume_preserving_equiv_real_prod.symm).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
  rw [hV,Complex.volume_ball, ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hq.le,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

example (b : ℝ) (hb : 0 ≤ b) (hb' : b < 1) :
    (∫⁻ x : Plane, ENNReal.ofReal (backwardGaussian 2 1 (L x) b)) ≤ 1 := by
  have h := (gaussian_mass_and_dissipation_of_slicewise_proper_flow X smooth immersed
    le_rfl hb hb' hb' proper flow 0 zero_le_one (fun q hq ↦ (ratio q hq).le)).1
  have hs : b ∈ Ico (0:ℝ) 1 := ⟨hb,hb'⟩
  simpa only [area b hs,congrFun (slice b hs) _,sub_zero,ENNReal.ofReal_one] using h

private theorem all_ratio (z : ℂ) (q : ℝ) (hq : 0 < q) :
    smoothFlowArea X smooth 0 ((fun x ↦ X (0,x)) ⁻¹' Metric.ball z q) ≤
      ENNReal.ofReal (1 * Real.pi * q ^ 2) := by
  rw [← ratio q hq,area 0 ⟨le_rfl,zero_lt_one⟩,slice 0 ⟨le_rfl,zero_lt_one⟩]
  have h (w : ℂ) : volume (L ⁻¹' Metric.ball w q) = volume (Metric.ball w q) :=
    (Complex.volume_preserving_equiv_real_prod.symm).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
  rw [h,h,Complex.volume_ball,Complex.volume_ball]

private noncomputable def m (s : ℝ) := (smoothFlowArea X smooth s).map (fun x ↦ X (s,x))

private theorem zoom_volume {k : ℝ} (hk : 0 < k) :
    parabolicAreaRescale 0 k (volume : Measure ℂ) = volume := by
  rw [parabolicAreaRescale_zero,dilateAreaMeasure,
    Measure.map_addHaar_smul (volume : Measure ℂ) (inv_ne_zero hk.ne'),
    Complex.finrank_real_complex,smul_smul,abs_of_pos (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _),mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,one_smul]

private theorem weak (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    IsWeakAreaBlowupAt (Ico 0 1) m 0 1 (fun _ ↦ volume) := by
  refine ⟨k,hp,hz,fun t ht ↦ ?_⟩
  have hI : ∀ᶠ j in atTop, 1 + k j^2 * t ∈ Ico 0 1 := by
    simpa only [sub_self] using
      (eventually_parabolicTime_mem_Ioo hp hz ht zero_lt_one (s := (1:ℝ))).mono
        (fun _ h ↦ Ioo_subset_Ico_self h)
  refine ⟨inferInstance,inferInstance,hI,fun f _ _ ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hI] with j hj
  have hm : m (1+k j^2*t) = volume := by
    rw [m,area _ hj,slice _ hj]
    exact Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rw [parabolicAreaFlowRescale,hm,zoom_volume (hp j)]

-- A nonzero, noncompact example of the terminal density assertion and
-- of the unnormalized (21) selection. No genus computation is assumed.
example :
    HasGaussianBlowupDensity m 0 1 (fun _ ↦ volume) 1 ∧
    ∃ (σ : ℕ → ℕ) (t : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice Plane ℂ),
      StrictMono σ ∧ Tendsto t atTop (𝓝 (-1)) ∧
      (∀ j, t j ≤ -1 ∧ (S j).position = fun x ↦ ((σ j:ℝ)+1) • L x) ∧
      Tendsto (fun j ↦ (S j).gaussianDefectLIntegral 0 0 (t j)) atTop (𝓝 0) := by
  let k (j : ℕ) := 1 / ((j:ℝ)+1)
  have hp (j : ℕ) : 0 < k j := by unfold k; positivity
  have hz : Tendsto k atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hA,d,hd,hZ⟩ := (weak k hp hz).gaussian_density_of_slicewise_proper_flow X smooth
    immersed proper flow 0 zero_le_one all_ratio zero_lt_one
  have hθ : Tendsto (fun r : ℝ ↦ (volume : Measure ℂ).real (Metric.ball 0 r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have he : volume (Metric.ball (0:ℂ) r) = ENNReal.ofReal (Real.pi*r^2) := by
      rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hr'.le,
        ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]
    rw [measureReal_def,he,ENNReal.toReal_ofReal (by positivity),div_self (by positivity)]
  have ht : (-1:ℝ) < 0 := by norm_num
  have hd' := hZ.density_le ht 0 (by dsimp [gaussianBallGrowthConstant]; positivity :
    0 ≤ gaussianBallGrowthConstant * 1) (hA _ ht 0) hθ
  obtain rfl := le_antisymm hd.2 hd'
  obtain ⟨σ,t,S,hσ,hwin,ht',hPhys,hD,_⟩ :=
    exists_gaussian_low_defect_slices_of_slicewise_proper_flow X smooth immersed proper flow
      0 zero_le_one (all_ratio 0) zero_lt_one k hp hz ht
  refine ⟨hZ,σ,t,S,hσ,ht',fun j ↦ ⟨(hwin j).2,?_⟩,hD⟩
  rw [(hPhys j).2.2.1]
  funext x
  have he := congrFun (slice _ (Ioo_subset_Ico_self (hPhys j).2.1)) x
  rw [parabolicMaterialPosition,he,sub_zero]
  simp only [k,one_div,inv_inv]

private theorem no_curvature (S : ProperImmersedSurfaceSlice Plane ℂ) :
    S.curvatureEnergyMeasure = 0 := by
  have he (x : Plane) : S.secondFundamentalSq x = 0 := by
    obtain ⟨i,hi⟩ := S.cover x
    have h := S.frameIndependent i _ ((S.charts i).map_source hi)
    have htop := h.span_eq_top_of_card_eq_finrank (by simp)
    rw [S.secondFundamentalSq_eq_chart hi]
    have hB : ⇑(Module.Basis.finTwoProd ℝ) = e₂ := by
      apply funext
      rw [Fin.forall_fin_two]
      simp
    simp only [chartSecondFundamentalSq,chartNormalHessian,hB,htop]
    simp
  simp [ProperImmersedSurfaceSlice.curvatureEnergyMeasure,he,← Pi.zero_def]

-- At the full flow entry the canonical finite-genus premise is retained.
-- The chosen slices have zero energy, so even the common exceptional
-- set has to be empty at every positive threshold.
example {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set Plane) ≤ (G : ℕ∞)) :
    let C := gaussianBallGrowthConstant * 1
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (S : ℕ → ProperImmersedSurfaceSlice Plane ℂ) (θ : ℂ → ℝ)
        (W : Measure (SurfaceVarifoldPoint ℂ)), surfaceVarifoldMass W = volume ∧
      HasIntegralPlaneTangents W θ ∧ (∀ x : ℂ, θ x = 1) ∧
      VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W ∧
      ∀ ε : ℝ, 0 < ε → HasCurvatureConcentrationSet S 0 (volume : Measure ℂ).support ∅ ε B := by
  intro C B
  obtain ⟨_,W,A,θ,τ,P,d,Λ,t,S,hd,h,hΛ,_,hS⟩ :=
    (weak _ (fun j ↦ by positivity : ∀ j : ℕ, 0 < 1/((j:ℝ)+1))
      tendsto_one_div_add_atTop_nhds_zero_nat).exists_integral_slices_of_slicewise_proper_flow
      X smooth immersed proper flow 0 zero_le_one all_ratio hG zero_lt_one
  obtain ⟨_,_,_,hm,_,_,hp,_,_,_,hT⟩ := h
  obtain ⟨hRaw,_,_,_,hQ⟩ := hS
  obtain ⟨_,_,_,_,hV,_,hL,_⟩ := hRaw
  let : Λ.Regular := hΛ
  have he : Λ = 0 := hL.unique (by
    intro f _ _
    simp only [no_curvature,integral_zero_measure,tendsto_const_nhds])
  subst Λ
  refine ⟨S,θ,W,hm,hp,fun x ↦ ?_,hV,fun ε he ↦ ?_⟩
  · have hx : x ∈ (volume : Measure ℂ).support := by rw [Measure.support_eq_univ]; trivial
    obtain ⟨hl,hu⟩ := (hT (-1) (by norm_num)).2.2.2.2.2 x hx
    simpa using le_antisymm (hu.trans hd.2) hl
  · obtain ⟨Q,hq,_⟩ := hQ ε he
    have heq : Q = ∅ := by
      ext x
      simp [hq.1,(ENNReal.ofReal_pos.mpr (sq_pos_of_pos he)).not_ge]
    rwa [← heq]

end LeanGeometry.Ilmanen1995.StaticPlane
