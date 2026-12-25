module

public import LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
public import LeanGeometry.Ilmanen1995.ClippedGaussSeamBudget
public import LeanGeometry.Ilmanen1995.FiniteSeamBallCover
public import LeanGeometry.Ilmanen1995.GaussLevelCurvatureBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-frame clipped Gauss cuts and multi-chart local-window seam budgets

This module provides three reusable ingredients for parameterized `κ`-small
disk-graph constructions in the proof of Ilmanen (1995) Theorem 1(iii):

1. `singleFrameAtomThreshold` and `exists_singleFrame_clipped_gauss_cut`:
   selects a regular Gauss-tilt level `L₀.value ∈ (1/128, 1/64)` for a single
   orthonormal two-frame `e₀` and a transverse clipping radius `r * u` with
   `u ∈ (1, 2)`, bounding both the seam arclength and the sum of ambient
   diameters of the finitely many compact connected seam components by `κ * r`.
2. `exists_pairwise_disjoint_closedBall_cover_of_ambient_diam` and
   `exists_singleFrame_merged_ball_cover`: encloses `1`-Lipschitz and
   `L_ret`-Lipschitz images of compact seam components in a single family of
   pairwise disjoint closed balls with total radius bounded by `(1 + L_ret) * B`.
3. `multiChartKappaBound` and `local_window_seam_budget_of_multiChart_patches`:
   flattens per-chart `(r / 4)`-separated patch seam lists into a single
   `List (Fin m × E2 × ℝ)` meeting the exact local-window hypothesis of
   `exists_subsurface_avoiding_locally_tiny_seam_balls_uncond`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ## Section 1: Single-frame curvature-atom threshold and clipped Gauss cut -/

/-- Curvature-atom threshold ensuring that a single orthonormal two-frame has a
regular Gauss-tilt level in `(1/128, 1/64)` whose clipped seam arclength and
component diameter sum are both at most `κ * r`. -/
public noncomputable def singleFrameAtomThreshold (C κ : ℝ) : ℝ :=
  min (1 / 16 : ℝ) (κ ^ 2 / (10 ^ 10 * max C 1))

public theorem singleFrameAtomThreshold_pos {C κ : ℝ} (hκ : 0 < κ) :
    0 < singleFrameAtomThreshold C κ := by
  unfold singleFrameAtomThreshold
  have h1 : (0 : ℝ) < 1 / 16 := by norm_num
  have h2 : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h3 : (0 : ℝ) < κ ^ 2 / (10 ^ 10 * max C 1) := by positivity
  exact lt_min h1 h3

public theorem singleFrameAtomThreshold_le_sixteenth (C κ : ℝ) :
    singleFrameAtomThreshold C κ ≤ 1 / 16 :=
  min_le_left _ _

section SingleFrameCut

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Select a normalized transverse clipping radius `u ∈ (1, 2)` and a regular
Gauss-tilt level `L₀` for a single orthonormal two-frame `e₀` inside a ball of
curvature energy below `singleFrameAtomThreshold Ω κ`, bounding both the seam
arclength in `Metric.ball y (r * u)` and the sum of ambient diameters of the
finitely many compact connected clipped components by `κ * r`. -/
public theorem exists_singleFrame_clipped_gauss_cut
    (S : ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀)
    {r κ Ω : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hΩ : 0 ≤ Ω)
    {x₀ y : E} (hy : y ∈ Metric.ball x₀ (r / 4))
    (hArea : S.area.real (S.position ⁻¹' Metric.ball x₀ (3 * r)) ≤ Ω * (3 * r) ^ 2)
    (hCurv : S.curvatureEnergyMeasure (Metric.closedBall x₀ (3 * r)) <
      ENNReal.ofReal (singleFrameAtomThreshold Ω κ)) :
    ∃ u ∈ Ioo (1 : ℝ) 2,
      ∃ L₀ : RegularMaterialScalarLevel S (S.gaussTilt e₀ (1 / 256)),
        L₀.value ∈ Ioo (1 / 128 : ℝ) (1 / 64) ∧
        L₀.TransverseToSphere y (r * u) ∧
        L₀.arclength (S.position ⁻¹' Metric.ball y (r * u)) ≤ ENNReal.ofReal (κ * r) ∧
        ∃ (n₀ : ℕ) (K : Fin n₀ → Set M),
          (∀ m, IsCompact (K m) ∧ IsConnected (K m)) ∧
          Pairwise (fun m m' ↦ Disjoint (K m) (K m')) ∧
          (⋃ m, K m) = S.position ⁻¹' Metric.closedBall y (r * u) ∩
            S.gaussTilt e₀ (1 / 256) ⁻¹' {L₀.value} ∧
          (∑ m, ENNReal.ofReal (Metric.diam (S.position '' K m))) ≤ ENNReal.ofReal (κ * r) := by
  have hball_sub : Metric.ball y (2 * r) ⊆ Metric.ball x₀ (3 * r) := by
    intro z hz
    have hzy : dist z y < 2 * r := Metric.mem_ball.mp hz
    have hyx : dist y x₀ < r / 4 := Metric.mem_ball.mp hy
    exact Metric.mem_ball.mpr (by linarith [dist_triangle z y x₀])
  have hball_cl : Metric.ball y (2 * r) ⊆ Metric.closedBall x₀ (3 * r) :=
    hball_sub.trans Metric.ball_subset_closedBall
  have hArea_fin : S.area (S.position ⁻¹' Metric.ball x₀ (3 * r)) ≠ ⊤ := by
    let _ := S.isFiniteMeasureOnCompacts_varifold
    let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass S.varifold
    have hlt : surfaceVarifoldMass S.varifold (Metric.closedBall x₀ (3 * r)) < ⊤ :=
      (isCompact_closedBall x₀ (3 * r)).measure_lt_top
    rw [S.surfaceVarifoldMass_eq,
      Measure.map_apply S.proper.continuous.measurable Metric.isClosed_closedBall.measurableSet]
      at hlt
    exact ne_of_lt ((measure_mono (preimage_mono Metric.ball_subset_closedBall)).trans_lt hlt)
  have hArea_y : S.area.real (S.position ⁻¹' Metric.ball y (2 * r)) ≤ Ω * (3 * r) ^ 2 :=
    (measureReal_mono (preimage_mono hball_sub) hArea_fin).trans hArea
  have hCurv_y : S.curvatureEnergyMeasure.real (Metric.ball y (2 * r)) ≤
      singleFrameAtomThreshold Ω κ := by
    have hlt : S.curvatureEnergyMeasure (Metric.ball y (2 * r)) <
        ENNReal.ofReal (singleFrameAtomThreshold Ω κ) :=
      (measure_mono hball_cl).trans_lt hCurv
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
    rwa [ENNReal.toReal_ofReal (singleFrameAtomThreshold_pos hκ).le] at h
  obtain ⟨L, hVals, hLen⟩ :=
    S.exists_gaussTilt_levels_with_arclength_budget hC3 (fun _ : Fin 1 ↦ e₀) (fun _ ↦ he₀)
      (by norm_num : (0 : ℝ) < 1 / 256) (by norm_num : (1 / 128 : ℝ) < 1 / 64) y (2 * r)
  have hMax_pos : 0 < max Ω 1 := lt_of_lt_of_le zero_lt_one (le_max_right Ω 1)
  have hThresh_le : singleFrameAtomThreshold Ω κ ≤ κ ^ 2 / (10 ^ 10 * max Ω 1) :=
    min_le_right _ _
  have hProd : S.area.real (S.position ⁻¹' Metric.ball y (2 * r)) *
      S.curvatureEnergyMeasure.real (Metric.ball y (2 * r)) ≤ (3 * r * κ / 10 ^ 5) ^ 2 := by
    calc S.area.real (S.position ⁻¹' Metric.ball y (2 * r)) *
            S.curvatureEnergyMeasure.real (Metric.ball y (2 * r))
        ≤ (Ω * (3 * r) ^ 2) * (κ ^ 2 / (10 ^ 10 * max Ω 1)) :=
          mul_le_mul hArea_y (hCurv_y.trans hThresh_le) measureReal_nonneg (by positivity)
      _ ≤ (max Ω 1 * (3 * r) ^ 2) * (κ ^ 2 / (10 ^ 10 * max Ω 1)) := by
          gcongr
          exact le_max_left Ω 1
      _ = (3 * r * κ / 10 ^ 5) ^ 2 := by
          field_simp [hMax_pos.ne']
  have hSqrt : Real.sqrt (S.area.real (S.position ⁻¹' Metric.ball y (2 * r)) *
      S.curvatureEnergyMeasure.real (Metric.ball y (2 * r))) ≤ 3 * r * κ / 10 ^ 5 :=
    (Real.sqrt_le_sqrt hProd).trans_eq (Real.sqrt_sq (by positivity))
  have hArclen_2r : (L 0).arclength (S.position ⁻¹' Metric.ball y (2 * r)) ≤
      ENNReal.ofReal (κ * r) := by
    simp only [Fin.sum_univ_one, Nat.cast_one, one_mul] at hLen
    refine hLen.trans (ENNReal.ofReal_le_ofReal ?_)
    have hval : 32 * Real.sqrt (S.area.real (S.position ⁻¹' Metric.ball y (2 * r)) *
        S.curvatureEnergyMeasure.real (Metric.ball y (2 * r))) / (1 / 64 - 1 / 128) ≤
        32 * (3 * r * κ / 10 ^ 5) / (1 / 64 - 1 / 128) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt (by norm_num)) (by norm_num)
    exact hval.trans (by
      rw [show 32 * (3 * r * κ / 10 ^ 5) / (1 / 64 - 1 / 128) =
        (12288 / 100000 : ℝ) * (κ * r) by ring]
      nlinarith [mul_pos hκ hr])
  have : NeBot (ae (volume.restrict (Ioo (1 : ℝ) 2))) := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo]
    norm_num
  have hAE : ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) 2)),
      u ∈ Ioo (1 : ℝ) 2 ∧ (L 0).TransverseToSphere y (r * u) :=
    (ae_restrict_mem measurableSet_Ioo).and
      ((ae_transverseToSphere_normalized L y hr).mono fun u hu ↦ hu 0)
  obtain ⟨u, hu, hTrans⟩ := hAE.exists
  have hCont : Continuous (S.gaussTilt e₀ (1 / 256)) :=
    (contDiff_gaussTiltScore e₀ (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
      (continuous_subtype_val.comp S.continuous_tangentPlane)
  obtain ⟨n₀, K, hK, hDisj, hUnion, _, hDiam⟩ :=
    (L 0).exists_clipped_components_with_diameter_budget hCont y (r * u) hTrans
  have hcb_sub : Metric.closedBall y (r * u) ⊆ Metric.ball y (2 * r) :=
    Metric.closedBall_subset_ball (by nlinarith [mul_lt_mul_of_pos_left hu.2 hr])
  have hArclen_u : (L 0).arclength (S.position ⁻¹' Metric.ball y (r * u)) ≤
      ENNReal.ofReal (κ * r) :=
    (measure_mono (preimage_mono (Metric.ball_subset_closedBall.trans hcb_sub))).trans hArclen_2r
  have hDiam_le : (∑ m, ENNReal.ofReal (Metric.diam (S.position '' K m))) ≤
      ENNReal.ofReal (κ * r) :=
    (hDiam.trans (measure_mono (inter_subset_left.trans (preimage_mono hcb_sub)))).trans hArclen_2r
  exact ⟨u, hu, L 0, hVals 0, hTrans, hArclen_u, n₀, K, hK, hDisj, hUnion, hDiam_le⟩

end SingleFrameCut

/-! ## Section 2: Disjoint closed-ball covers from ambient seam diameters -/

section MergedBallCovers

private theorem continuousOn_and_diam_le_of_dist_le
    {X E P : Type*} [TopologicalSpace X] [PseudoMetricSpace E] [PseudoMetricSpace P]
    {A : Set X} {F : X → E} {g : X → P} {C : ℝ}
    (hA : IsCompact A) (hF : ContinuousOn F A) (hC : 0 ≤ C)
    (hg : ∀ a ∈ A, ∀ b ∈ A, dist (g a) (g b) ≤ C * dist (F a) (F b)) :
    ContinuousOn g A ∧ Metric.diam (g '' A) ≤ C * Metric.diam (F '' A) := by
  have hg_cont : ContinuousOn g A := by
    intro a ha
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
    have hEv : ∀ᶠ b in 𝓝[A] a, dist (F b) (F a) < ε / (C + 1) :=
      Metric.tendsto_nhds.mp (hF a ha).tendsto (ε / (C + 1)) hε'
    filter_upwards [self_mem_nhdsWithin, hEv] with b hb hba
    calc dist (g b) (g a) ≤ C * dist (F b) (F a) := hg b hb a ha
      _ ≤ (C + 1) * dist (F b) (F a) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hba (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hF_bdd : Bornology.IsBounded (F '' A) := (hA.image_of_continuousOn hF).isBounded
  refine ⟨hg_cont, Metric.diam_le_of_forall_dist_le (mul_nonneg hC Metric.diam_nonneg) ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact (hg a ha b hb).trans (mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem hF_bdd (mem_image_of_mem F ha) (mem_image_of_mem F hb)) hC)

/-- Cover the images of finitely many compact sets `K i` under a map `g : X → P`
that is `L_g`-Lipschitz relative to `F : X → E` by pairwise disjoint closed balls
in `P` whose radii sum to at most `L_g * B`. -/
public theorem exists_pairwise_disjoint_closedBall_cover_of_ambient_diam
    {ι X E P : Type*} [Fintype ι] [TopologicalSpace X] [PseudoMetricSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (K : ι → Set X) (F : X → E) (g : X → P) {L_g B : ℝ}
    (hK : ∀ i, IsCompact (K i)) (hF : ∀ i, ContinuousOn F (K i))
    (hL : 0 ≤ L_g) (hB : 0 ≤ B)
    (hg : ∀ i, ∀ a ∈ K i, ∀ b ∈ K i, dist (g a) (g b) ≤ L_g * dist (F a) (F b))
    (hDiam : (∑ i, ENNReal.ofReal (Metric.diam (F '' K i))) ≤ ENNReal.ofReal B) :
    ∃ (t : Finset ι) (p : ι → P) (d : ι → ℝ),
      (∀ v ∈ t, 0 ≤ d v) ∧
      (∀ v ∈ t, ∀ w ∈ t, v ≠ w →
        Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w))) ∧
      (⋃ i, g '' K i) ⊆ ⋃ v ∈ t, Metric.closedBall (p v) (d v) ∧
      (∑ v ∈ t, d v) ≤ L_g * B := by
  have hInfo (i : ι) := continuousOn_and_diam_le_of_dist_le (hK i) (hF i) hL (hg i)
  have hEnclose (i : ι) : ∃ c : P, g '' K i ⊆ Metric.closedBall c (Metric.diam (g '' K i)) := by
    have hComp : IsCompact (g '' K i) := (hK i).image_of_continuousOn (hInfo i).1
    simpa only [image_id] using exists_closedBall_enclosing_compact_projection id continuous_id hComp
  choose c hc using hEnclose
  obtain ⟨t, p, d, _, hd, hDisj, hCov, hSum⟩ :=
    exists_pairwise_disjoint_closedBall_cover_sum_radii (Finset.univ : Finset ι) c
      (fun i ↦ Metric.diam (g '' K i)) (fun _ _ ↦ Metric.diam_nonneg)
  have hSumF : (∑ i, Metric.diam (F '' K i)) ≤ B := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Metric.diam_nonneg)] at hDiam
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDiam
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ Metric.diam_nonneg),
      ENNReal.toReal_ofReal hB] at h
  refine ⟨t, p, d, hd, hDisj, ?_, ?_⟩
  · refine Subset.trans ?_ hCov
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hc i hi⟩
  · calc ∑ v ∈ t, d v
        = ∑ i, Metric.diam (g '' K i) := hSum
      _ ≤ ∑ i, L_g * Metric.diam (F '' K i) := Finset.sum_le_sum fun i _ ↦ (hInfo i).2
      _ = L_g * ∑ i, Metric.diam (F '' K i) := (Finset.mul_sum _ _ _).symm
      _ ≤ L_g * B := mul_le_mul_of_nonneg_left hSumF hL

/-- Merge the images of `n₀` compact seam components under a `1`-Lipschitz map
`g₀` and an `L_ret`-Lipschitz map `h` (both measured relative to `F`) into a
single pairwise disjoint closed-ball cover in `P₀` with radius sum at most
`(1 + L_ret) * B`. -/
public theorem exists_singleFrame_merged_ball_cover
    {X E P₀ : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
    {n₀ : ℕ} (K : Fin n₀ → Set X) (F : X → E) (g₀ h : X → P₀) {L_ret B : ℝ}
    (hK : ∀ m, IsCompact (K m)) (hF : ∀ m, ContinuousOn F (K m))
    (hL : 0 ≤ L_ret) (hB : 0 ≤ B)
    (hg₀ : ∀ m, ∀ a ∈ K m, ∀ b ∈ K m, dist (g₀ a) (g₀ b) ≤ dist (F a) (F b))
    (hh : ∀ m, ∀ a ∈ K m, ∀ b ∈ K m, dist (h a) (h b) ≤ L_ret * dist (F a) (F b))
    (hDiam : (∑ m, ENNReal.ofReal (Metric.diam (F '' K m))) ≤ ENNReal.ofReal B) :
    ∃ (t_both : Finset (Fin n₀ ⊕ Fin n₀)) (p_both : Fin n₀ ⊕ Fin n₀ → P₀)
      (d_both : Fin n₀ ⊕ Fin n₀ → ℝ),
      (∀ v ∈ t_both, 0 ≤ d_both v) ∧
      (∀ v ∈ t_both, ∀ w ∈ t_both, v ≠ w →
        Disjoint (Metric.closedBall (p_both v) (d_both v))
          (Metric.closedBall (p_both w) (d_both w))) ∧
      ((⋃ m, g₀ '' K m) ∪ (⋃ m, h '' K m)) ⊆
        ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) ∧
      (∑ v ∈ t_both, d_both v) ≤ (1 + L_ret) * B := by
  have h0 (m : Fin n₀) := continuousOn_and_diam_le_of_dist_le (hK m) (hF m) zero_le_one
    (fun a ha b hb ↦ by simpa only [one_mul] using hg₀ m a ha b hb)
  have h1 (m : Fin n₀) := continuousOn_and_diam_le_of_dist_le (hK m) (hF m) hL (hh m)
  let A : Fin n₀ ⊕ Fin n₀ → Set P₀ := Sum.elim (fun m ↦ g₀ '' K m) (fun m ↦ h '' K m)
  have hEnclose (v : Fin n₀ ⊕ Fin n₀) : ∃ c : P₀, A v ⊆ Metric.closedBall c (Metric.diam (A v)) := by
    have hComp : IsCompact (A v) := by
      cases v with
      | inl m => exact (hK m).image_of_continuousOn (h0 m).1
      | inr m => exact (hK m).image_of_continuousOn (h1 m).1
    simpa only [image_id] using exists_closedBall_enclosing_compact_projection id continuous_id hComp
  choose c hc using hEnclose
  obtain ⟨t_both, p_both, d_both, _, hd, hDisj, hCov, hSum⟩ :=
    exists_pairwise_disjoint_closedBall_cover_sum_radii (Finset.univ : Finset (Fin n₀ ⊕ Fin n₀)) c
      (fun v ↦ Metric.diam (A v)) (fun _ _ ↦ Metric.diam_nonneg)
  have hSumF : (∑ m, Metric.diam (F '' K m)) ≤ B := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Metric.diam_nonneg)] at hDiam
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDiam
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ Metric.diam_nonneg),
      ENNReal.toReal_ofReal hB] at hr
  refine ⟨t_both, p_both, d_both, hd, hDisj, ?_, ?_⟩
  · refine Subset.trans ?_ hCov
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hz
      exact mem_iUnion₂.mpr ⟨Sum.inl m, Finset.mem_univ _, hc (Sum.inl m) hm⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hz
      exact mem_iUnion₂.mpr ⟨Sum.inr m, Finset.mem_univ _, hc (Sum.inr m) hm⟩
  · calc ∑ v ∈ t_both, d_both v
        = ∑ v : Fin n₀ ⊕ Fin n₀, Metric.diam (A v) := hSum
      _ = (∑ m, Metric.diam (g₀ '' K m)) + (∑ m, Metric.diam (h '' K m)) :=
          Fintype.sum_sum_type _
      _ ≤ (∑ m, 1 * Metric.diam (F '' K m)) + (∑ m, L_ret * Metric.diam (F '' K m)) :=
          add_le_add (Finset.sum_le_sum fun m _ ↦ (h0 m).2)
            (Finset.sum_le_sum fun m _ ↦ (h1 m).2)
      _ = (1 + L_ret) * ∑ m, Metric.diam (F '' K m) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← add_mul]
      _ ≤ (1 + L_ret) * B := mul_le_mul_of_nonneg_left hSumF (by linarith)

end MergedBallCovers

/-! ## Section 3: Multi-chart local-window seam budget -/

/-- Upper bound on the single-patch seam parameter `κ` guaranteeing that
flattened `(r / 4)`-separated patch seam lists across `m` charts with distortion
`L_dist` and per-patch constant `C_seam` satisfy the local-window threshold
`(4 * r) / (1000 * L ^ (m + 1))`. -/
public noncomputable def multiChartKappaBound (m : ℕ) (L L_dist C_seam : ℝ) : ℝ :=
  1 / (1000 * L ^ (m + 1) * ((m : ℝ) + 1) * (128 * L_dist + 1) ^ 2 * C_seam)

public theorem multiChartKappaBound_pos {m : ℕ} {L L_dist C_seam : ℝ}
    (hL : 2 ≤ L) (hLd : 1 ≤ L_dist) (hC : 0 < C_seam) :
    0 < multiChartKappaBound m L L_dist C_seam := by
  unfold multiChartKappaBound
  have hLpos : 0 < L := by linarith
  have hLdpos : 0 < 128 * L_dist + 1 := by linarith
  positivity

private lemma sum_filter_fin_eq_list_filter_sum {α : Type*} (l : List α) (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin l.length ↦ P l[i]), f l[i]) =
      ((l.filter (fun a ↦ decide (P a))).map f).sum := by
  rw [Finset.sum_filter]
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [Fin.getElem_fin] at ih
    change (∑ i : Fin (t.length + 1), if P (a :: t)[i] then f (a :: t)[i] else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, ih]
    by_cases ha : P a <;> simp [ha]

private lemma sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map (fun x ↦ ((g x).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma sum_map_finRange (k : ℕ) (f : Fin k → ℝ) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
  rw [Fin.sum_univ_def]

private lemma list_filter_map_snd_sum_le {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ)
    (hf : ∀ a ∈ l, 0 ≤ f a) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ f a := hf a (by simp)
    have ht : ∀ x ∈ t, 0 ≤ f x := fun x hx ↦ hf x (by simp [hx])
    cases hp : p a <;> simp [hp]
    · linarith [ih ht]
    · linarith [ih ht]

/-- Flatten per-chart patch seam-ball lists `B_pat j α` into a single list
tagged with chart indices `j : Fin m`. -/
public def multiChartFlatBalls {m : ℕ} (n_j : Fin m → ℕ)
    (B_pat : ∀ j : Fin m, Fin (n_j j) → List (E2 × ℝ)) : List (Fin m × E2 × ℝ) :=
  (List.finRange m).flatMap fun j ↦
    (List.finRange (n_j j)).flatMap fun α ↦
      (B_pat j α).map fun p ↦ (j, p)

/-- Membership characterization for `multiChartFlatBalls`. -/
public theorem mem_balls_iff {m : ℕ} (n_j : Fin m → ℕ)
    (B_pat : ∀ j : Fin m, Fin (n_j j) → List (E2 × ℝ)) (b : Fin m × E2 × ℝ) :
    b ∈ multiChartFlatBalls n_j B_pat ↔
      ∃ (j : Fin m) (α : Fin (n_j j)), b.1 = j ∧ b.2 ∈ B_pat j α := by
  rcases b with ⟨b1, b2⟩
  constructor
  · intro hb
    simp only [multiChartFlatBalls, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at hb
    obtain ⟨j, α, p, hp, heq⟩ := hb
    cases heq
    exact ⟨b1, α, rfl, hp⟩
  · rintro ⟨j, α, h1, h2⟩
    simp only [multiChartFlatBalls, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨j, α, b2, h2, Prod.ext h1.symm rfl⟩

open Classical in
/-- Flatten per-chart `(r / 4)`-separated seam-ball lists `B_pat j α` into a
single list `balls : List (Fin m × E2 × ℝ)` meeting the exact validity and
local-window radius-sum hypotheses of
`exists_subsurface_avoiding_locally_tiny_seam_balls_uncond` with
`R_win = 4 * r` and `η = (4 * r) / (1000 * L ^ (m + 1))`. -/
public theorem local_window_seam_budget_of_multiChart_patches
    {Y : Type*} [TopologicalSpace Y]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2) (K : Fin m → Set E2)
    {L L_dist C_seam r κ : ℝ}
    (hL : 2 ≤ L) (hLd : 1 ≤ L_dist) (hC : 0 < C_seam) (hr : 0 < r)
    (hκ : κ ∈ Ioc 0 (multiChartKappaBound m L L_dist C_seam))
    (n_j : Fin m → ℕ)
    (c_pat : ∀ j : Fin m, Fin (n_j j) → E2)
    (hsep : ∀ j (α β : Fin (n_j j)), α ≠ β → r / 4 ≤ dist (c_pat j α) (c_pat j β))
    (B_pat : ∀ j : Fin m, Fin (n_j j) → List (E2 × ℝ))
    (hB_in : ∀ j α, ∀ b ∈ B_pat j α,
      0 ≤ b.2 ∧ Metric.closedBall b.1 b.2 ⊆ K j ∧
        Metric.closedBall b.1 b.2 ⊆ Metric.ball (c_pat j α) (12 * L_dist * r))
    (hB_sum : ∀ j α, ((B_pat j α).map Prod.snd).sum ≤ C_seam * κ * r)
    (hDist : ∀ j j' (w : E2), w ∈ K j →
      ∃ w' : E2, ∀ z ∈ K j',
        (e j').symm z ∈ (e j).symm '' Metric.closedBall w (4 * r) →
          dist z w' < 4 * L_dist * r) :
    ∃ balls : List (Fin m × E2 × ℝ),
      (∀ b, b ∈ balls ↔ ∃ (j : Fin m) (α : Fin (n_j j)), b.1 = j ∧ b.2 ∈ B_pat j α) ∧
      (∀ b ∈ balls, 0 ≤ b.2.2 ∧ Metric.closedBall b.2.1 b.2.2 ⊆ K b.1) ∧
      (∀ (j : Fin m) (w : E2), w ∈ K j →
        (∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦
          (((e balls[i].1).symm '' Metric.closedBall balls[i].2.1 balls[i].2.2) ∩
            ((e j).symm '' Metric.closedBall w (4 * r))).Nonempty),
          balls[i].2.2) < (4 * r) / (1000 * L ^ (m + 1))) := by
  let balls : List (Fin m × E2 × ℝ) := multiChartFlatBalls n_j B_pat
  have hmem_iff := mem_balls_iff n_j B_pat
  have hvalid : ∀ b ∈ balls, 0 ≤ b.2.2 ∧ Metric.closedBall b.2.1 b.2.2 ⊆ K b.1 := by
    intro b hb
    obtain ⟨j, α, hbj, hbp⟩ := (hmem_iff b).mp hb
    have h := hB_in j α b.2 hbp
    exact ⟨h.1, hbj ▸ h.2.1⟩
  refine ⟨balls, hmem_iff, hvalid, fun j w hw ↦ ?_⟩
  let P (b : Fin m × E2 × ℝ) : Prop :=
    (((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
      ((e j).symm '' Metric.closedBall w (4 * r))).Nonempty
  have hsum_eq :
      (∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦ P balls[i]), balls[i].2.2) =
        ∑ j' : Fin m, ∑ α : Fin (n_j j'),
          (((B_pat j' α).filter (fun p ↦ decide (P (j', p)))).map Prod.snd).sum := by
    rw [sum_filter_fin_eq_list_filter_sum balls P (fun b ↦ b.2.2)]
    simp only [balls, multiChartFlatBalls, List.filter_flatMap, List.filter_map]
    rw [sum_map_flatMap, sum_map_finRange]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [sum_map_flatMap, sum_map_finRange]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [Function.comp_def]
  have hchart_le (j' : Fin m) :
      (∑ α : Fin (n_j j'),
        (((B_pat j' α).filter (fun p ↦ decide (P (j', p)))).map Prod.snd).sum) ≤
          (128 * L_dist + 1) ^ 2 * (C_seam * κ * r) := by
    obtain ⟨w', hw'⟩ := hDist j j' w hw
    let active : Finset (Fin (n_j j')) := Finset.univ.filter fun α ↦
      ∃ p ∈ B_pat j' α, P (j', p)
    have hrestrict :
        (∑ α : Fin (n_j j'),
          (((B_pat j' α).filter (fun p ↦ decide (P (j', p)))).map Prod.snd).sum) =
          ∑ α ∈ active, (((B_pat j' α).filter (fun p ↦ decide (P (j', p)))).map Prod.snd).sum := by
      symm
      refine Finset.sum_subset (Finset.subset_univ active) fun α _ hnot ↦ ?_
      have hnone : ∀ p ∈ B_pat j' α, ¬ P (j', p) := fun p hp hP ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ α, p, hp, hP⟩)
      have hempty : (B_pat j' α).filter (fun p ↦ decide (P (j', p))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        simpa using hnone p hp
      simp [hempty]
    have hc_inj : Injective (c_pat j') := by
      intro α β heq
      by_contra hne
      have h := hsep j' α β hne
      rw [heq, dist_self] at h
      linarith
    let T : Finset E2 := active.image (c_pat j')
    have hT_card : T.card = active.card := Finset.card_image_of_injective active hc_inj
    have hT_ball : ∀ q ∈ T, q ∈ Metric.ball w' (16 * L_dist * r) := by
      intro q hq
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨p, hp, ⟨y, hy1, hy2⟩⟩ := (Finset.mem_filter.mp hα).2
      obtain ⟨z, hz_cb, rfl⟩ := hy1
      have hzK : z ∈ K j' := (hB_in j' α p hp).2.1 hz_cb
      have hzc : dist z (c_pat j' α) < 12 * L_dist * r :=
        Metric.mem_ball.mp ((hB_in j' α p hp).2.2 hz_cb)
      have hzw : dist z w' < 4 * L_dist * r := hw' z hzK hy2
      have htri := dist_triangle (c_pat j' α) z w'
      rw [dist_comm (c_pat j' α) z] at htri
      exact Metric.mem_ball.mpr (by linarith)
    have hT_sep : ∀ q₁ ∈ T, ∀ q₂ ∈ T, q₁ ≠ q₂ → r / 4 ≤ dist q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂ hne
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hq₂
      exact hsep j' α β (fun h ↦ hne (congrArg (c_pat j') h))
    have hpack := card_separated_net_in_ball_le w' (by positivity : 0 < 16 * L_dist * r)
      (by positivity : 0 < r / 4) T hT_ball hT_sep
    have hpack_eq : (2 * (16 * L_dist * r) / (r / 4) + 1) ^ 2 = (128 * L_dist + 1) ^ 2 := by
      field_simp [hr.ne']
      ring
    rw [hT_card, hpack_eq] at hpack
    rw [hrestrict]
    calc ∑ α ∈ active, (((B_pat j' α).filter (fun p ↦ decide (P (j', p)))).map Prod.snd).sum
        ≤ ∑ α ∈ active, ((B_pat j' α).map Prod.snd).sum :=
          Finset.sum_le_sum fun α _ ↦
            list_filter_map_snd_sum_le (B_pat j' α) (fun p ↦ decide (P (j', p))) Prod.snd
              (fun p hp ↦ (hB_in j' α p hp).1)
      _ ≤ ∑ _α ∈ active, (C_seam * κ * r) := Finset.sum_le_sum fun α _ ↦ hB_sum j' α
      _ = (active.card : ℝ) * (C_seam * κ * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (128 * L_dist + 1) ^ 2 * (C_seam * κ * r) := by
          have hnonneg : 0 ≤ C_seam * κ * r := by have := hκ.1; positivity
          exact mul_le_mul_of_nonneg_right hpack hnonneg
  have hLpos : 0 < L := by linarith
  have hLdpos : 0 < 128 * L_dist + 1 := by linarith
  have hDenPos : 0 < 1000 * L ^ (m + 1) * ((m : ℝ) + 1) * (128 * L_dist + 1) ^ 2 * C_seam := by
    positivity
  have htotal : (m : ℝ) * ((128 * L_dist + 1) ^ 2 * (C_seam * κ * r)) <
      (4 * r) / (1000 * L ^ (m + 1)) := by
    have h1 : (m : ℝ) * ((128 * L_dist + 1) ^ 2 * (C_seam * κ * r)) ≤
        (m : ℝ) * ((128 * L_dist + 1) ^ 2 * (C_seam * multiChartKappaBound m L L_dist C_seam * r)) := by
      gcongr
      exact hκ.2
    have h2 : (m : ℝ) * ((128 * L_dist + 1) ^ 2 *
        (C_seam * multiChartKappaBound m L L_dist C_seam * r)) =
        ((m : ℝ) / ((m : ℝ) + 1)) * (r / (1000 * L ^ (m + 1))) := by
      unfold multiChartKappaBound
      field_simp [hLpos.ne', hLdpos.ne', hC.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]
    have h3 : ((m : ℝ) / ((m : ℝ) + 1)) * (r / (1000 * L ^ (m + 1))) <
        1 * (r / (1000 * L ^ (m + 1))) := by
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      exact (div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
    have h4 : 1 * (r / (1000 * L ^ (m + 1))) < (4 * r) / (1000 * L ^ (m + 1)) := by
      have : 0 < r / (1000 * L ^ (m + 1)) := by positivity
      rw [show (4 * r) / (1000 * L ^ (m + 1)) = 4 * (r / (1000 * L ^ (m + 1))) by ring]
      linarith
    exact (h1.trans_eq h2).trans_lt (h3.trans h4)
  rw [hsum_eq]
  calc ∑ j' : Fin m, ∑ α : Fin (n_j j'),
          (((B_pat j' α).filter (fun p ↦ decide (P (j', p)))).map Prod.snd).sum
      ≤ ∑ _j' : Fin m, ((128 * L_dist + 1) ^ 2 * (C_seam * κ * r)) :=
        Finset.sum_le_sum fun j' _ ↦ hchart_le j'
    _ = (m : ℝ) * ((128 * L_dist + 1) ^ 2 * (C_seam * κ * r)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < (4 * r) / (1000 * L ^ (m + 1)) := htotal

end LeanGeometry.Ilmanen1995
