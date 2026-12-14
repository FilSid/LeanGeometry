module

public import LeanGeometry.Ilmanen1995.ParabolicDefectCylinder
public import LeanGeometry.Ilmanen1995.NormalizedTrackProper
import LeanGeometry.Ilmanen1995.SpacetimeProperness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Geometry of prescribed parabolic zooms of one preterminal flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open time domain of a parabolic zoom of the physical flow before
the pole. Each fixed negative compact interval is eventually contained. -/
@[expose] public def parabolicPreterminalTimeSet (T scale : ℝ) : Set ℝ :=
  (fun t ↦ T + scale ^ 2 * t) ⁻¹' Ioo 0 T

/-- Actual material mean curvature scales by the zoom parameter. -/
@[expose] public noncomputable def parabolicMaterialMeanCurvature
    (T scale : ℝ) (H : ℝ × M → E) (z : ℝ × M) : E :=
  scale • H (T + scale ^ 2 * z.1, z.2)

/-- Normal position from the recentered pole scales with the immersion. -/
@[expose] public noncomputable def parabolicMaterialNormalPosition
    (T scale : ℝ) (N : ℝ × M → E) (z : ℝ × M) : E :=
  scale⁻¹ • N (T + scale ^ 2 * z.1, z.2)

/-- The residual formed from the two transported material fields is the
physical residual at the corresponding time multiplied by the scale. -/
public theorem parabolicMaterial_residual_eq_scaled
    (T : ℝ) {scale : ℝ} (hscale : 0 < scale) (H N : ℝ × M → E) (z : ℝ × M) :
    parabolicMaterialMeanCurvature T scale H z +
        (2 * (-z.1))⁻¹ • parabolicMaterialNormalPosition T scale N z =
      scale • (H (T + scale ^ 2 * z.1,z.2) +
        (2 * (T - (T + scale ^ 2 * z.1)))⁻¹ • N (T + scale ^ 2 * z.1,z.2)) := by
  have hcoef : (2 * (-z.1))⁻¹ * scale⁻¹ = scale * (2 * (T - (T + scale ^ 2 * z.1)))⁻¹ := by
    rw [show T - (T + scale ^ 2 * z.1) = -(scale ^ 2 * z.1) by ring]
    by_cases hz : z.1 = 0
    · simp [hz]
    · field_simp
  simp only [parabolicMaterialMeanCurvature, parabolicMaterialNormalPosition,
    smul_add, smul_smul, hcoef]

/-- Squaring the actual rescaled residual gives the transported energy
density used in the parabolic defect cylinder. -/
public theorem parabolicMaterial_residual_sq_eq_defect
    (T : ℝ) {scale : ℝ} (hscale : 0 < scale) (H N : ℝ × M → E) (z : ℝ × M) :
    ‖parabolicMaterialMeanCurvature T scale H z +
        (2 * (-z.1))⁻¹ • parabolicMaterialNormalPosition T scale N z‖ ^ 2 =
      parabolicMaterialSquaredDefect T scale
        (fun q ↦ ‖H q + (2 * (T - q.1))⁻¹ • N q‖ ^ 2) z := by
  rw [parabolicMaterial_residual_eq_scaled T hscale, norm_smul,
    Real.norm_eq_abs, abs_of_pos hscale, mul_pow, parabolicMaterialSquaredDefect]

/-- The actual zoom domain is open. -/
public theorem isOpen_parabolicPreterminalTimeSet (T scale : ℝ) :
    IsOpen (parabolicPreterminalTimeSet T scale) :=
  isOpen_Ioo.preimage ((continuous_const.add (continuous_const.mul continuous_id)) :
    Continuous (fun t : ℝ ↦ T + scale ^ 2 * t))

/-- For any prescribed positive scales tending to zero, a fixed closed
negative window maps strictly inside the preterminal physical interval. -/
public theorem eventually_parabolicPreterminalTimeSet_contains_Icc
    {T a b : ℝ} (hT : 0 < T) (hb : b < 0) (scale : ℕ → ℝ)
    (hscale : ∀ j, 0 < scale j) (hzero : Tendsto scale atTop (𝓝 0)) :
    ∀ᶠ j in atTop, Icc a b ⊆ parabolicPreterminalTimeSet T (scale j) := by
  have hLeft : Tendsto (fun j ↦ T + (scale j)^2 * a) atTop (𝓝 T) := by
    simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide), zero_mul, add_zero] using
      (tendsto_const_nhds (x := T)).add ((hzero.pow 2).mul_const a)
  filter_upwards [hLeft.eventually (eventually_gt_nhds hT)] with j hj
  intro s hs
  refine ⟨hj.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hs.1 (sq_nonneg (scale j))) T), ?_⟩
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (pow_pos (hscale j) 2) (hs.2.trans_lt hb))

section Measurable

variable [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]

/-- The actual transported position and two material fields are measurable
on the full measurable parameter space. -/
public theorem measurable_parabolicMaterial_fields
    (y : E) (T scale : ℝ) (F H N : ℝ × M → E)
    (hFM : Measurable F) (hHM : Measurable H) (hNM : Measurable N) :
    Measurable (parabolicMaterialPosition y T scale F) ∧
      Measurable (parabolicMaterialMeanCurvature T scale H) ∧
      Measurable (parabolicMaterialNormalPosition T scale N) := by
  let q (z : ℝ × M) := (T + scale ^ 2 * z.1,z.2)
  have hq : Measurable q :=
    (measurable_const.add (measurable_const.mul measurable_fst)).prodMk measurable_snd
  exact ⟨((hFM.comp hq).sub_const y).const_smul _, (hHM.comp hq).const_smul _,
    (hNM.comp hq).const_smul _⟩

end Measurable

variable [TopologicalSpace M] [MeasurableSpace M] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1200000 in
/-- Every fixed closed negative window of the prescribed zoom sequence
eventually carries the actual smooth material MCF geometry. Closed-window
properness follows by restricting a preceding physical track and applying
the parabolic coordinate change. -/
public theorem eventually_prescribedZoomFlowGeometry
    {I : Set ℝ} {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane)
    (p : ℕ → Plane → M) (hp : ∀ l, Measurable (p l))
    (y : E) (F H N : ℝ × M → E)
    (hTrack : ∀ t ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ (q.1, F (q.1,q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p l w.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p l w.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (hH : ContinuousOn H (I ×ˢ (univ : Set M))) (hN : ContinuousOn N (I ×ˢ (univ : Set M)))
    (hHN : ∀ l s z, s ∈ Ico 0 T → z ∈ (a l).target →
      H (s,p l z) = chartMeanCurvatureVector (fun w ↦ F (s,p l w)) frame z ∧
      N (s,p l z) = chartNormalPosition (fun w ↦ F (s,p l w)) frame y z)
    (μ : Kernel ℝ M) [IsSFiniteKernel μ]
    (hμ : ∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    (scale : ℕ → ℝ) (hscale : ∀ j, 0 < scale j) (hzero : Tendsto scale atTop (𝓝 0))
    {u v : ℝ} (huv : u ≤ v) (hv : v < 0) :
    ∀ᶠ j in atTop,
      let P := Icc u v
      let J := parabolicPreterminalTimeSet T (scale j)
      let G := parabolicMaterialPosition y T (scale j) F
      let H₁ := parabolicMaterialMeanCurvature T (scale j) H
      let N₁ := parabolicMaterialNormalPosition T (scale j) N
      let ν := parabolicMaterialKernel T (scale j) μ
      P ⊆ J ∧
      IsProperMap (fun q : P × M ↦ (q.1, G (q.1,q.2))) ∧
      (∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ G (z.1,p l z.2)) (J ×ˢ (a l).target)) ∧
      (∀ l z, z ∈ J ×ˢ (a l).target →
        LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ G (w.1,p l w.2)) z (0,frame i))) ∧
      (∀ l z, z ∈ P ×ˢ (a l).target →
        fderiv ℝ (fun w : ℝ × Plane ↦ G (w.1,p l w.2)) z (1,0) =
          chartMeanCurvatureVector (fun w ↦ G (z.1,p l w)) frame z.2) ∧
      ContinuousOn H₁ (J ×ˢ univ) ∧ ContinuousOn N₁ (J ×ˢ univ) ∧
      (∀ l s, s ∈ P → ∀ z ∈ (a l).target,
        H₁ (s,p l z) = chartMeanCurvatureVector (fun w ↦ G (s,p l w)) frame z ∧
        N₁ (s,p l z) = chartNormalPosition (fun w ↦ G (s,p l w)) frame 0 z) ∧
      (∀ s ∈ J, ∀ l, (ν s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ G (s,p l z)) (a l).target)).map (p l)) := by
  filter_upwards [eventually_parabolicPreterminalTimeSet_contains_Icc (a := u) hT hv scale hscale hzero]
    with j hj
  let c := scale j
  let time (t : ℝ) := T + c^2*t
  let q (z : ℝ × M) := (time z.1,z.2)
  let J := parabolicPreterminalTimeSet T c
  let G := parabolicMaterialPosition y T c F
  let P := Icc u v
  have hc : 0 < c := hscale j
  have hTimeI {t : ℝ} (ht : t ∈ J) : time t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hU := hTimeI (hj (show u ∈ P from ⟨le_rfl,huv⟩))
  have hV := hTimeI (hj (show v ∈ P from ⟨huv,le_rfl⟩))
  have hSub : Icc (time u) (time v) ⊆ Icc 0 (time v) := fun _ h ↦ ⟨hU.1.trans h.1,h.2⟩
  have hTrackP := isProperMap_spacetime_track_of_relatively_closed (F := fun t x ↦ F (t,x)) hSub
    (isClosed_Icc.preimage continuous_subtype_val) (hTrack (time v) hV)
  have hTrackG := isProperMap_parabolicMaterialPosition_track F y T c u v hc.ne' hTrackP
  have hO : Ioo 0 T ⊆ I := Ioo_subset_Ico_self.trans hWin
  have hGC (l : ℕ) :=
    material_chart_mcf_parabolicRescale isOpen_Ioo (a l).open_target frame y T hc
      ((hF l).mono (prod_mono hO (Subset.refl _)))
      (fun z hz ↦ hFrame l z ⟨hO hz.1,hz.2⟩)
      (fun z hz ↦ hFlow l z ⟨Ioo_subset_Ico_self hz.1,hz.2⟩)
  have hqc : Continuous q := ((continuous_const.add (continuous_const.mul continuous_fst)) :
    Continuous (fun z : ℝ × M ↦ time z.1)).prodMk continuous_snd
  have hMap : MapsTo q (J ×ˢ (univ : Set M)) (I ×ˢ (univ : Set M)) :=
    fun _ hz ↦ ⟨hWin (hTimeI hz.1),hz.2⟩
  refine ⟨hj,hTrackG,fun l ↦ (hGC l).1,fun l ↦ (hGC l).2.1,
    (fun l z hz ↦ (hGC l).2.2 z ⟨hj hz.1,hz.2⟩),
    continuousOn_const.smul (hH.comp hqc.continuousOn hMap),
    continuousOn_const.smul (hN.comp hqc.continuousOn hMap),?_,?_⟩
  · intro l s hs z hz
    let f (w : Plane) := F (time s,p l w)
    let f₂ (w : ℝ × Plane) := F (w.1,p l w.2)
    have ht : time s ∈ Ico 0 T := hTimeI (hj hs)
    have hAt : DifferentiableAt ℝ f₂ (time s,z) := by
      have hF₂ : ContDiffOn ℝ 2 f₂ (Ioo 0 T ×ˢ (a l).target) :=
        (hF l).mono (prod_mono hO (Subset.refl _))
      exact (hF₂.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_Ioo.prod (a l).open_target).mem_nhds
          (show (time s,z) ∈ Ioo 0 T ×ˢ (a l).target from ⟨hj hs,hz⟩))
    have hf (e : Plane) : fderiv ℝ f z e = fderiv ℝ f₂ (time s,z) (0,e) :=
      DFunLike.congr_fun (hAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (time s) z)).fderiv e
    have hLI : LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w ↦ f w-y) z (frame i)) := by
      simp only [fderiv_sub_const,hf]
      exact hFrame l (time s,z) ⟨hWin ht,hz⟩
    have hh := hHN l (time s) z ht hz
    constructor
    · change c • H (time s,p l z) = chartMeanCurvatureVector (c⁻¹ • (fun w ↦ f w-y)) frame z
      rw [chartMeanCurvatureVector_ambient_smul _ _ _ hLI (inv_ne_zero hc.ne'), inv_inv,
        chartMeanCurvatureVector_sub_const,hh.1]
    · change c⁻¹ • N (time s,p l z) = chartNormalPosition (c⁻¹ • (fun w ↦ f w-y)) frame 0 z
      have hNorm := chartNormalPosition_ambient_smul (fun w ↦ f w-y) frame (0 : E) z
        (inv_ne_zero hc.ne')
      rw [hh.2]
      simpa only [chartNormalPosition, fderiv_sub_const, smul_zero, sub_zero] using hNorm.symm
  · intro s hs l
    rw [parabolicMaterialKernel_apply]
    exact parabolicMaterialMeasure_restrict_gramArea y T c s F μ (a l).source (a l).target
      (p l) (hp l) (hμ (time s) (hWin (hTimeI hs)) l)

end LeanGeometry.Ilmanen1995
