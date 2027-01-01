module

public import LeanGeometry.Ilmanen1995.CrossingCutClosure
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusSheetCount
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
import LeanGeometry.Ilmanen1995.BallHypersurfaceSeparation
import LeanGeometry.Ilmanen1995.EmbeddedHypersurfaceSeparation
import LeanGeometry.Ilmanen1995.EmbeddedRegularLocus
import LeanGeometry.Ilmanen1995.LabeledImageLimits
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Smoothness of the embedded regular locus (Ilmanen 1995, Theorem 2, Step 1)

Combines `HasIntegralGaussianBlowup.unit_component_smooth_graphs`,
`exists_single_transverse_vertical_segment`, `exists_sphere_miss_of_regular_cut`,
`ball_separation_of_single_transverse_segment`, and
`multiplicity_smooth_of_component_ball_separation` to prove unconditionally that
every point `p ∈ spt ‖W‖ \ Q` outside the curvature concentration set `Q` is
both a multiplicity-`m` smooth embedded self-shrinker point and a smooth
embedded self-shrinker point. -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set Topology Function ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

section EmbeddedRegularLocusTheorem

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Smoothness of the embedded regular locus** (Ilmanen 1995,
Theorem 2, Step 1). For a Gaussian blowup with integral tangents and a selected
sequence without persistent positive volume crossing in bounded windows,
for all sufficiently small `ε > 0` there
exists a curvature concentration set `Q` such that every point
`p ∈ (surfaceVarifoldMass W).support \ Q` is both a multiplicity-`m` smooth
embedded self-shrinker point and a smooth embedded self-shrinker point. -/
public theorem HasIntegralGaussianBlowup.embedded_regular_locus_of_no_thick_crossing
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hthin : ∀ R > 0, ∀ δ > 0, ∀ᶠ i in atTop, ¬ HasThickSheetCrossing (S i).position R δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (surfaceVarifoldMass W).support \ Q,
        IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧ IsSmoothEmbeddedShrinkerAt W p := by
  let : W.Regular := h.2.1
  have hg : HasSurfaceTangentGraph W A θ τ := h.2.2.2.2.1
  have hθ : HasIntegralPlaneTangents W θ := h.2.2.2.2.2.2.1
  have hsupp_eq : (surfaceVarifoldMass W).support = (ν (-1)).support := by
    rw [h.2.2.2.1]
  have hPhys := hsel.1.2.2.2.1
  have hC3 : ∀ j i, ContDiffOn ℝ 3 ((S j).position ∘ (S j).inverse i) ((S j).charts i).target :=
    fun j i ↦ (hPhys j).2.2.2.2.2.1 i
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) 2 (S j).position :=
    fun j ↦ (hPhys j).2.2.2.2.1.of_le (by decide)
  have hMass_C : ∀ j x r, 0 < r →
      surfaceVarifoldMass (S j).varifold (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ 2) :=
    fun j x r hr ↦ (hPhys j).2.2.2.2.2.2 x r hr
  have hv_all : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W := hsel.1.2.2.2.2.1
  have hΛ_all : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ :=
    hsel.1.2.2.2.2.2.2.1
  filter_upwards [h.unit_component_smooth_graphs hsel] with ε ⟨Q, hQ, hp_all⟩
  refine ⟨Q, hQ, fun p hp ↦ ?_⟩
  have hp' : p ∈ (ν (-1)).support \ Q := ⟨hsupp_eq ▸ hp.1, hp.2⟩
  obtain ⟨m, hm, _hθp, hscale⟩ := hp_all p hp'
  obtain ⟨a, ⟨s, _hs_Icc, V, hX, hL, _hsupp_u, hcount, _hneg, hV_info⟩, _ha_pos⟩ :=
    ((hscale ((1 : ℝ) / 16) (by norm_num)).and self_mem_nhdsWithin).exists
  have hs_pos : 0 < s := hL.1
  obtain ⟨hV_reg, φ, t_seq, A_comp, hφ, ht_seq, hl, hEmb_d, hPart⟩ := hX
  have hEmb : ∀ i j, IsClosedEmbedding ((A_comp i j).domRestrict (S (φ i)).position) :=
    fun i j ↦ (hEmb_d i j).1
  have hDens : ∀ i j, ∀ z ∈ Metric.closedBall p (t_seq i), ∀ r ∈ Ioc (0 : ℝ) (t_seq i),
      (S (φ i)).area.real (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball z r) <
        Real.pi * (1 + (1 : ℝ) / 16) * r ^ 2 :=
    fun i j ↦ (hEmb_d i j).2
  have hv : VagueMeasureTendsto (fun i ↦ (S (φ i)).varifold) atTop W :=
    hv_all.comp hφ.tendsto_atTop
  have he : ∀ R, 0 < R → Tendsto (fun i ↦ (S (φ i)).defectEnergy 1 R) atTop (𝓝 0) :=
    fun R hR ↦ (hsel.1.unit_defect R hR).comp hφ.tendsto_atTop
  have hgr : ∀ j, HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p :=
    fun j ↦ (hV_info j).2.2.1
  refine multiplicity_smooth_of_no_thick_sheet_crossing hdim hg hθ hm hL hcount hgr
    hV_reg ht_seq hl hEmb hPart hv he hsm
    (fun i x ↦ mfderiv_injective_of_slice (hPhys i).2.2.2.2.1 x)
    (fun R hR δ hδ ↦ hφ.tendsto_atTop.eventually (hthin R hR δ hδ)) ?_
  intro e δ h u hdata δ' h' hshrink j
  let : (V j).Regular := hV_reg j
  obtain ⟨hδ, hh, hCyl_dh_sub, hu_sm, hu_p, hdu_p, hu_bd_dh, hTan, hN_eq⟩ := hdata j
  obtain ⟨hδ', hδ'_le, hh', hh'_le, hCyl_sub, hu_bd⟩ := hshrink j
  -- Height trapping of component j inside frameCylinder (e j) p (δ' j) (h' j) around u j.
  have hS_trap : ∀ ε_t : ℝ, 0 < ε_t → ∀ᶠ i in atTop,
      ∀ z ∈ frameCylinder (e j) p (δ' j) (h' j) ∩
        (S (φ i)).position '' (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)),
        abs (⟪z, e j 2⟫_ℝ - u j (frameCoord (e j) z)) < ε_t := by
    intro ε_t hε_t
    have hK_eq : closure (frameCylinder (e j) p (δ' j) (h' j)) ⊆
        frameCylinder (e j) p (δ j) (h j) := by
      intro z hz
      have hcoord_cont : Continuous (fun w : E ↦ ‖frameCoord (e j) w - frameCoord (e j) p‖) :=
        ((frameCoord (e j)).continuous.sub continuous_const).norm
      have hinner_cont : Continuous (fun w : E ↦ |⟪w - p, e j 2⟫_ℝ|) :=
        ((continuous_id.sub continuous_const).inner continuous_const).abs
      have h1 : ‖frameCoord (e j) z - frameCoord (e j) p‖ ≤ δ' j :=
        closure_minimal (fun w (hw : w ∈ frameCylinder (e j) p (δ' j) (h' j)) ↦ hw.1.le)
          (isClosed_le hcoord_cont continuous_const) hz
      have h2 : |⟪z - p, e j 2⟫_ℝ| ≤ h' j :=
        closure_minimal (fun w (hw : w ∈ frameCylinder (e j) p (δ' j) (h' j)) ↦ hw.2.le)
          (isClosed_le hinner_cont continuous_const) hz
      exact ⟨lt_of_le_of_lt h1 (by linarith), lt_of_le_of_lt h2 (by linarith)⟩
    let K : Set E := closure (frameCylinder (e j) p (δ' j) (h' j))
    have hK_sub_ball : K ⊆ Metric.ball p (s / 2) := hK_eq.trans hCyl_dh_sub
    have hK_compact : IsCompact K :=
      (isCompact_closedBall p (s / 2)).of_isClosed_subset isClosed_closure
        (hK_sub_ball.trans Metric.ball_subset_closedBall)
    have hK_sub_s : K ⊆ Metric.ball p s :=
      hK_sub_ball.trans (Metric.ball_subset_ball (by linarith))
    have hu_cb_sub : Metric.closedBall (frameCoord (e j) p) ((δ' j + δ j) / 2) ⊆
        Metric.ball (frameCoord (e j) p) (δ j) :=
      Metric.closedBall_subset_ball (by linarith)
    have hu_uc : UniformContinuousOn (u j) (Metric.closedBall (frameCoord (e j) p) ((δ' j + δ j) / 2)) :=
      (isCompact_closedBall _ _).uniformContinuousOn_of_continuous (hu_sm.continuousOn.mono hu_cb_sub)
    obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (ε_t / 2) (half_pos hε_t)
    let δ_rad : ℝ := min (min (ε_t / 2) δ_u) (min ((δ j - δ' j) / 2) (h j - h' j))
    have hδ_rad_pos : 0 < δ_rad := by
      refine lt_min (lt_min (half_pos hε_t) hδ_u_pos) (lt_min (by linarith) (by linarith))
    have hH_j := (IsComponentLabeling.image_limits (X := fun i ↦ S (φ i)) hθ hl ht_seq hv he j
      (fun i ↦ hEmb i j) (hPart j)).2 K hK_compact hK_sub_s δ_rad hδ_rad_pos
    filter_upwards [hH_j] with i hHi z hz
    have hz_in : z ∈ K ∩ (S (φ i)).position '' A_comp i j :=
      ⟨subset_closure hz.1, by obtain ⟨x, hx, rfl⟩ := hz.2; exact ⟨x, hx.1, rfl⟩⟩
    obtain ⟨w, hwN, hzw⟩ := Metric.mem_thickening_iff.mp (hHi.1 hz_in)
    have hdist_zw : ‖z - w‖ < δ_rad := by simpa [dist_eq_norm] using hzw
    have hdist_fc : ‖frameCoord (e j) z - frameCoord (e j) w‖ ≤ ‖z - w‖ := by
      rw [← map_sub, Prod.norm_def, max_le_iff]
      constructor
      · simp only [frameCoord, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
          Real.norm_eq_abs, real_inner_comm]
        calc |⟪z - w, e j 0⟫_ℝ|
            ≤ ‖z - w‖ * ‖e j 0‖ := abs_real_inner_le_norm _ _
          _ = ‖z - w‖ := by rw [(e j).orthonormal.1 0, mul_one]
      · simp only [frameCoord, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
          Real.norm_eq_abs, real_inner_comm]
        calc |⟪z - w, e j 1⟫_ℝ|
            ≤ ‖z - w‖ * ‖e j 1‖ := abs_real_inner_le_norm _ _
          _ = ‖z - w‖ := by rw [(e j).orthonormal.1 1, mul_one]
    have hdist_e2 : |⟪z, e j 2⟫_ℝ - ⟪w, e j 2⟫_ℝ| ≤ ‖z - w‖ := by
      rw [← inner_sub_left]
      calc |⟪z - w, e j 2⟫_ℝ|
          ≤ ‖z - w‖ * ‖e j 2‖ := abs_real_inner_le_norm _ _
        _ = ‖z - w‖ := by rw [(e j).orthonormal.1 2, mul_one]
    have hw_fc_mid : dist (frameCoord (e j) w) (frameCoord (e j) p) < (δ' j + δ j) / 2 := by
      have h1 : dist (frameCoord (e j) w) (frameCoord (e j) p) ≤
          dist (frameCoord (e j) w) (frameCoord (e j) z) +
            dist (frameCoord (e j) z) (frameCoord (e j) p) := dist_triangle _ _ _
      have h2 : dist (frameCoord (e j) w) (frameCoord (e j) z) < (δ j - δ' j) / 2 := by
        rw [dist_comm, dist_eq_norm]
        exact lt_of_le_of_lt hdist_fc
          (lt_of_lt_of_le hdist_zw ((min_le_right _ _).trans (min_le_left _ _)))
      have h3 : dist (frameCoord (e j) z) (frameCoord (e j) p) < δ' j := by
        rw [dist_eq_norm]; exact hz.1.1
      linarith
    have hw_cyl : w ∈ frameCylinder (e j) p (δ j) (h j) := by
      constructor
      · rw [← dist_eq_norm]; linarith
      · rw [inner_sub_left]
        have h1 : |⟪w, e j 2⟫_ℝ - ⟪p, e j 2⟫_ℝ| ≤
            |⟪w, e j 2⟫_ℝ - ⟪z, e j 2⟫_ℝ| + |⟪z, e j 2⟫_ℝ - ⟪p, e j 2⟫_ℝ| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (⟪w, e j 2⟫_ℝ - ⟪z, e j 2⟫_ℝ) (⟪z, e j 2⟫_ℝ - ⟪p, e j 2⟫_ℝ)
        have h2 : |⟪w, e j 2⟫_ℝ - ⟪z, e j 2⟫_ℝ| < h j - h' j := by
          rw [abs_sub_comm]
          exact lt_of_le_of_lt hdist_e2
            (lt_of_lt_of_le hdist_zw ((min_le_right _ _).trans (min_le_right _ _)))
        have h3 : |⟪z, e j 2⟫_ℝ - ⟪p, e j 2⟫_ℝ| < h' j := by
          rw [← inner_sub_left]; exact hz.1.2
        linarith
    have hw_eq : ⟪w, e j 2⟫_ℝ = u j (frameCoord (e j) w) := by
      have : w ∈ (surfaceVarifoldMass (V j)).support ∩ frameCylinder (e j) p (δ j) (h j) :=
        ⟨hwN, hw_cyl⟩
      rw [hN_eq] at this
      exact this.2
    have hdu : |u j (frameCoord (e j) w) - u j (frameCoord (e j) z)| < ε_t / 2 := by
      have hfc_lt : dist (frameCoord (e j) w) (frameCoord (e j) z) < δ_u := by
        rw [dist_comm, dist_eq_norm]
        exact lt_of_le_of_lt hdist_fc
          (lt_of_lt_of_le hdist_zw ((min_le_left _ _).trans (min_le_right _ _)))
      have hzc : dist (frameCoord (e j) z) (frameCoord (e j) p) ≤ (δ' j + δ j) / 2 := by
        have : dist (frameCoord (e j) z) (frameCoord (e j) p) < δ' j := by
          rw [dist_eq_norm]; exact hz.1.1
        linarith
      exact hδ_u (frameCoord (e j) w) (Metric.mem_closedBall.mpr hw_fc_mid.le)
        (frameCoord (e j) z) (Metric.mem_closedBall.mpr hzc) hfc_lt
    have hdz : |⟪z, e j 2⟫_ℝ - ⟪w, e j 2⟫_ℝ| < ε_t / 2 :=
      lt_of_le_of_lt hdist_e2
        (lt_of_lt_of_le hdist_zw ((min_le_left _ _).trans (min_le_left _ _)))
    calc |⟪z, e j 2⟫_ℝ - u j (frameCoord (e j) z)|
        = |(⟪z, e j 2⟫_ℝ - ⟪w, e j 2⟫_ℝ) + (u j (frameCoord (e j) w) - u j (frameCoord (e j) z))| := by
          rw [hw_eq]; ring_nf
      _ ≤ |⟪z, e j 2⟫_ℝ - ⟪w, e j 2⟫_ℝ| + |u j (frameCoord (e j) w) - u j (frameCoord (e j) z)| :=
          abs_add_le _ _
      _ < ε_t / 2 + ε_t / 2 := add_lt_add hdz hdu
      _ = ε_t := add_halves _
  have hDens_Vj : ∀ z ∈ Metric.ball p s, z ∈ (surfaceVarifoldMass (V j)).support →
      Tendsto (fun r ↦ (surfaceVarifoldMass (V j)).real (Metric.ball z r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 1) := (hL.2.2.1 j).2.2
  have hseg := exists_single_transverse_vertical_segment hdim (e j) hC3 hsm hMass_C hΛ_all
    hs_pos (hgr j) hTan hδ hδ' hδ'_le hh' hh'_le hCyl_sub hu_sm hu_p hdu_p hu_bd hN_eq
    hDens_Vj hφ ht_seq hl (fun i ↦ hDens i j) (hPart j) hS_trap
  have ht_pos_ev : ∀ᶠ i in atTop, s / 2 < t_seq i :=
    ht_seq.eventually (Ioi_mem_nhds (half_lt_self hs_pos))
  filter_upwards [hseg, ht_pos_ev] with i hseg_i ht_i
  obtain ⟨y_seg, w₀, s₀, _hy_seg, hw₀, hs₀, hz_bot'_mem, hz_top'_mem,
    hz_bot'_conn, hz_top'_conn, hcross, huniq, htrans⟩ := hseg_i
  have hti_pos : 0 < t_seq i := lt_trans (half_pos hs_pos) ht_i
  have hA_cl_compact : IsCompact (A_comp i j) :=
    isCompact_component_of_labeling (hl i) j
  have hA₀_open : IsOpen (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)) :=
    IsComponentLabeling.open_part (hl i) j
  have hA₀_conn : IsConnected (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)) :=
    isConnected_open_part_of_regular_cut (hl i) j
  obtain ⟨q_miss, hq_sph, hq_miss⟩ := exists_sphere_miss_of_regular_cut hdim (e j) (hl i) j
  have hsep := ball_separation_of_single_transverse_segment_of_injOn hdim hti_pos
    (hsm (φ i)) (injOn_iff_injective.mpr (hEmb i j).injective)
    hA_cl_compact hA₀_open hA₀_conn inter_subset_left (fun x hx ↦ hx.2) rfl
    (fun x _ ↦ mfderiv_injective_of_slice (hPhys (φ i)).2.2.2.2.1 x)
    hq_sph hq_miss hz_bot'_mem.1 hz_top'_mem.1 hz_bot'_mem.2 hz_top'_mem.2
    hw₀ hs₀ hcross huniq htrans
  have hP_eq :
      connectedComponentIn
        (Metric.ball p (t_seq i) \
          (S (φ i)).position '' (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)))
        (frameLift (e j) y_seg (⟪p, e j 2⟫_ℝ - 3 * h' j / 4)) =
      connectedComponentIn
        (Metric.ball p (t_seq i) \
          (S (φ i)).position '' (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)))
        (frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ - 3 * h' j / 4) (frameCoord (e j) p)) :=
    (connectedComponentIn_eq hz_bot'_conn).symm
  have hTop_eq :
      connectedComponentIn
        (Metric.ball p (t_seq i) \
          (S (φ i)).position '' (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)))
        (frameLift (e j) y_seg (⟪p, e j 2⟫_ℝ + 3 * h' j / 4)) =
      connectedComponentIn
        (Metric.ball p (t_seq i) \
          (S (φ i)).position '' (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)))
        (frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ + 3 * h' j / 4) (frameCoord (e j) p)) :=
    (connectedComponentIn_eq hz_top'_conn).symm
  constructor
  · intro hz_top_in
    have hcomp_eq :
        connectedComponentIn
          (Metric.ball p (t_seq i) \
            (S (φ i)).position '' (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)))
          (frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ + 3 * h' j / 4) (frameCoord (e j) p)) =
        connectedComponentIn
          (Metric.ball p (t_seq i) \
            (S (φ i)).position '' (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)))
          (frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ - 3 * h' j / 4) (frameCoord (e j) p)) :=
      (connectedComponentIn_eq hz_top_in).symm
    have hz_top'_in :
        frameLift (e j) y_seg (⟪p, e j 2⟫_ℝ + 3 * h' j / 4) ∈
          connectedComponentIn
            (Metric.ball p (t_seq i) \
              (S (φ i)).position '' (A_comp i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)))
            (frameLift (e j) y_seg (⟪p, e j 2⟫_ℝ - 3 * h' j / 4)) := by
      rw [hP_eq, ← hcomp_eq, ← hTop_eq]
      exact mem_connectedComponentIn hz_top'_mem
    exact hsep.1 hz_top'_in
  · rw [← hP_eq]
    exact hsep.2

/-- **Smoothness of the embedded regular locus** (Ilmanen 1995,
Theorem 2, Step 1). For a Gaussian blowup with integral tangents and a selected
sequence with eventually countable double values in each bounded window,
for all sufficiently small `ε > 0` there
exists a curvature concentration set `Q` such that every point
`p ∈ (surfaceVarifoldMass W).support \ Q` is both a multiplicity-`m` smooth
embedded self-shrinker point and a smooth embedded self-shrinker point. -/
public theorem HasIntegralGaussianBlowup.embedded_regular_locus_of_countable_contacts
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hct : ∀ R > 0, ∀ᶠ i in atTop, {z ∈ Metric.ball (0 : E) R |
      ∃ a b, a ≠ b ∧ (S i).position a = z ∧ (S i).position b = z}.Countable) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (surfaceVarifoldMass W).support \ Q,
        IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧ IsSmoothEmbeddedShrinkerAt W p := by
  refine h.embedded_regular_locus_of_no_thick_crossing hdim hsel ?_
  intro R hR δ _
  filter_upwards [hct R hR] with i hcount hi
  exact hi.not_countable_double_values (S i).proper.continuous hcount

/-- **Unconditional smoothness of the embedded regular locus** (Ilmanen 1995,
Theorem 2, Step 1). For a Gaussian blowup with integral tangents and a selected
sequence of globally embedded slices, for all sufficiently small `ε > 0` there
exists a curvature concentration set `Q` such that every point
`p ∈ (surfaceVarifoldMass W).support \ Q` is both a multiplicity-`m` smooth
embedded self-shrinker point and a smooth embedded self-shrinker point. -/
public theorem HasIntegralGaussianBlowup.embedded_regular_locus_smooth
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (surfaceVarifoldMass W).support \ Q,
        IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧ IsSmoothEmbeddedShrinkerAt W p := by
  refine h.embedded_regular_locus_of_countable_contacts hdim hsel fun R _ ↦
    Eventually.of_forall fun i ↦ (countable_empty : (∅ : Set E).Countable).mono ?_
  rintro z ⟨_, a, b, hn, ha, hb⟩
  exact (hn (hInj i (ha.trans hb.symm))).elim

end EmbeddedRegularLocusTheorem

end LeanGeometry.Ilmanen1995
