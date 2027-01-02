module

public import LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
public import LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionChart
public import LeanGeometry.Ilmanen1995.MaterialGaussTilt
public import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform limit-plane and moving-normal retraction patch on shrinker atlas charts

For any sheet index `i₀` and point `y₀ ∈ range (D.atlas.ιMap i₀)` of an
`UnconditionalShrinkerAtlasData` whose image `x₀ := D.atlas.immersion y₀` satisfies
`Λ {x₀} < ENNReal.ofReal (1 / 4)`, this module extracts:

* a local `C^∞` moving-normal tubular retraction `(U_ret, t_ret, r_ret)` around `y₀`,
* the limit tangent plane `T₀ : SurfacePlane E`, an orthonormal 2-frame `e₀ : Fin 2 → E`
  spanning `P₀ : Submodule ℝ E` with `P₀.starProjection = T₀.val`, and linear isometries
  `b_iso : P₀ ≃ₗᵢ[ℝ] ℂ` and `coord : P₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`,
* a local `C^∞` limit projection chart `e_φ₀ : OpenPartialHomeomorph D.atlas.manifold P₀`,
* a positive radius `ρ₀ > 0` and an open neighborhood `W_y₀` of `y₀` such that on
  `Metric.ball x₀ (4 * ρ₀)` the sheet `D.atlas.D i₀` is a `(1 / 8)`-Lipschitz graph over `P₀`,
  the retraction derivative satisfies `‖fderiv ℝ (D.atlas.immersion ∘ r_ret) z - T₀.val‖ ≤ 1 / 32`
  with `fderiv ℝ (D.atlas.immersion ∘ r_ret) x₀ = T₀.val`, normal fibers tilt by at most `1 / 16`,
  `r_ret` maps `Metric.ball x₀ (3 * ρ₀)` (and every `Metric.closedBall x_c (3 * r)` for
  `y_c ∈ W_y₀`, `r ∈ Ioc 0 ρ₀`) into `e_φ₀.source`, and the eventual low-tilt area lower bound,
  Hausdorff closeness to `D.atlas.D i₀`, sphere projection separation, and retraction closeness
  hold uniformly for every center `y_c ∈ W_y₀` and every scale `r ∈ Ioc 0 ρ₀`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section LocalHelpers

variable {M E : Type*}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `μHE[2]` on `ℂ` agrees with standard Lebesgue `volume` on `ℂ`. -/
private theorem euclideanHausdorffMeasure_two_complex (s : Set ℂ) :
    (μHE[2] : Measure ℂ) s = volume s := by
  have h := (LinearMap.id : ℂ →ₗ[ℝ] ℂ).euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  simp only [Complex.finrank_real_complex, LinearMap.id_coe, Set.image_id,
    LinearMap.normDet_id, ENNReal.ofReal_one, one_mul] at h
  exact h

/-- Operator-norm bound on `fderiv ℝ (f ∘ g)` yields a Lipschitz bound for a convex ball. -/
private theorem norm_sub_le_of_fderiv_sub_le_on_ball
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f : F₁ → F₂} {L : F₁ →L[ℝ] F₂} {x : F₁} {R C : ℝ} (_hC : 0 ≤ C)
    (hdiff : ∀ z ∈ Metric.ball x R, DifferentiableAt ℝ f z)
    (hbound : ∀ z ∈ Metric.ball x R, ‖fderiv ℝ f z - L‖ ≤ C)
    {z₁ z₂ : F₁} (hz₁ : z₁ ∈ Metric.ball x R) (hz₂ : z₂ ∈ Metric.ball x R) :
    ‖(f z₁ - L z₁) - (f z₂ - L z₂)‖ ≤ C * ‖z₁ - z₂‖ := by
  have hsub_diff : DifferentiableOn ℝ (fun z ↦ f z - L z) (Metric.ball x R) :=
    fun z hz ↦ ((hdiff z hz).sub L.differentiableAt).differentiableWithinAt
  have hsub_bd : ∀ z ∈ Metric.ball x R, ‖fderivWithin ℝ (fun w ↦ f w - L w) (Metric.ball x R) z‖ ≤ C := by
    intro z hz
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
    have hfd := ((hdiff z hz).hasFDerivAt.sub L.hasFDerivAt).fderiv
    change fderiv ℝ (fun w ↦ f w - L w) z = fderiv ℝ f z - L at hfd
    rw [hfd]
    exact hbound z hz
  exact (convex_ball x R).norm_image_sub_le_of_norm_fderivWithin_le hsub_diff hsub_bd hz₂ hz₁

/-- Local Hausdorff closeness of `D.compSet i₀ k` to `D.atlas.D i₀` on `closedBall x_c r`
without requiring global `IsFiniteMeasureOnCompacts (D.sheetVarifold i₀)`. -/
private theorem compSet_eventually_close_to_D_local
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {Λ : Measure E} [IsFiniteMeasureOnCompacts Λ]
    (hΛ_vague : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    (i : D.atlas.ι)
    {x_c : E} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hsubU : Metric.closedBall x_c (r + η) ⊆ D.atlas.U i)
    (hΛ_small : Λ (Metric.closedBall x_c (r + η)) < ENNReal.ofReal (1 / 4)) :
    ∀ᶠ k in atTop, ∀ m ∈ D.compSet i k,
      (S (D.diag k)).position m ∈ Metric.closedBall x_c r →
      ∃ z ∈ D.atlas.D i, dist ((S (D.diag k)).position m) z < η := by
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, ∃ m ∈ D.compSet i k,
      (S (D.diag k)).position m ∈ Metric.closedBall x_c r ∧
      ∀ z ∈ D.atlas.D i, η ≤ dist ((S (D.diag k)).position m) z := by
    simpa [Filter.Frequently, not_forall, not_exists, not_lt] using hnot
  obtain ⟨_, hEmb⟩ := D.eventually_embedded_compSet i
  have hΛ_ev : ∀ᶠ k in atTop,
      (S (D.diag k)).curvatureEnergyMeasure (Metric.closedBall x_c (r + η / 2)) <
        ENNReal.ofReal (1 / 4) := by
    let : ∀ k, IsFiniteMeasureOnCompacts (S (D.diag k)).curvatureEnergyMeasure :=
      fun k ↦ (S (D.diag k)).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
    exact vague_eventually_closedBall_lt hΛ_vague (by linarith) (by linarith) hΛ_small
  have hEmb_ev : ∀ᶠ k in atTop,
      IsClosed (D.compSet i k) ∧
      IsOpen (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U i) ∧
      (S (D.diag k)).curvatureEnergyMeasure (Metric.closedBall x_c (r + η / 2)) <
        ENNReal.ofReal (1 / 4) := by
    filter_upwards [hEmb.2, hΛ_ev] with k hk1 hk2
    exact ⟨hk1.1, hk1.2.1, hk2⟩
  have hfreq_good : ∃ᶠ k in atTop,
      IsClosed (D.compSet i k) ∧
      IsOpen (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U i) ∧
      (S (D.diag k)).curvatureEnergyMeasure (Metric.closedBall x_c (r + η / 2)) <
        ENNReal.ofReal (1 / 4) ∧
      ∃ m ∈ D.compSet i k,
        (S (D.diag k)).position m ∈ Metric.closedBall x_c r ∧
        ∀ z ∈ D.atlas.D i, η ≤ dist ((S (D.diag k)).position m) z := by
    exact (hfreq.and_eventually hEmb_ev).mono fun k ⟨hex, h1, h2, h3⟩ ↦ ⟨h1, h2, h3, hex⟩
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq_good
  choose m_seq hm_comp hm_in hm_far using fun n ↦ (hφ n).2.2.2
  let y_seq : ℕ → E := fun n ↦ (S (D.diag (φ n))).position (m_seq n)
  obtain ⟨y_lim, hy_lim_in, ψ, hψ_mono, hy_tend⟩ :=
    (isCompact_closedBall x_c r).tendsto_subseq (fun n ↦ hm_in n)
  have hy_lim_far : ∀ z ∈ D.atlas.D i, η ≤ dist y_lim z := by
    intro z hz
    have ht : Tendsto (fun l ↦ dist (y_seq (ψ l)) z) atTop (𝓝 (dist y_lim z)) :=
      hy_tend.dist tendsto_const_nhds
    exact ge_of_tendsto ht (Eventually.of_forall fun l ↦ hm_far (ψ l) z hz)
  have hρ_pos : 0 < η / 4 := by linarith
  have hlow_ev : ∀ᶠ l in atTop,
      (Real.pi / 2) * (η / 4) ^ 2 ≤
        (S (D.diag (φ (ψ l)))).area.real
          (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
            Metric.ball y_lim (η / 2)) := by
    filter_upwards [hy_tend.eventually (Metric.ball_mem_nhds y_lim hρ_pos)] with l hl
    let k := φ (ψ l)
    let Sk := S (D.diag k)
    let Uk := D.compSet i k ∩ Sk.position ⁻¹' D.atlas.U i
    let yl := y_seq (ψ l)
    have hball_sub : Metric.closedBall yl (η / 4) ⊆ Metric.closedBall x_c (r + η / 2) := by
      intro w hw
      rw [Metric.mem_closedBall]
      have h1 := Metric.mem_closedBall.mp hw
      have h2 := Metric.mem_closedBall.mp (hm_in (ψ l))
      linarith [dist_triangle w yl x_c]
    have hball_sub_lim : Metric.ball yl (η / 4) ⊆ Metric.ball y_lim (η / 2) := by
      intro w hw
      rw [Metric.mem_ball]
      have h1 := Metric.mem_ball.mp hw
      have h2 : dist yl y_lim < η / 4 := Metric.mem_ball.mp hl
      linarith [dist_triangle w yl y_lim]
    have hball_subU : Metric.closedBall yl (η / 4) ⊆ D.atlas.U i :=
      hball_sub.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hsubU)
    have hUk_open : IsOpen Uk := (hφ (ψ l)).2.1
    have hK_comp : IsCompact (Uk ∩ Sk.position ⁻¹' Metric.closedBall yl (η / 4)) := by
      have heq : Uk ∩ Sk.position ⁻¹' Metric.closedBall yl (η / 4) =
          D.compSet i k ∩ Sk.position ⁻¹' Metric.closedBall yl (η / 4) := by
        ext x; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, hball_subU h3⟩, h3⟩
      rw [heq]
      exact (Sk.proper.isCompact_preimage (isCompact_closedBall yl (η / 4))).of_isClosed_subset
        ((hφ (ψ l)).1.inter (Metric.isClosed_closedBall.preimage Sk.proper.continuous))
        inter_subset_right
    have hmult := ProperImmersedSurfaceSlice.local_multiplicity_bound (S := Sk) hUk_open hK_comp
      hρ_pos (η := 1 / 4) (by norm_num) (by norm_num)
    have hcard_ge : (1 : ℝ) ≤ (Nat.card ↥(Uk ∩ Sk.position ⁻¹' {yl}) : ℝ) := by
      let := ((Sk.finite_position_fiber yl).subset
        (show Uk ∩ Sk.position ⁻¹' {yl} ⊆ _ from inter_subset_right)).to_subtype
      have hne : Nonempty ↥(Uk ∩ Sk.position ⁻¹' {yl}) :=
        ⟨⟨m_seq (ψ l), ⟨hm_comp (ψ l), hball_subU (Metric.mem_closedBall_self hρ_pos.le)⟩, rfl⟩⟩
      exact_mod_cast Nat.card_pos (α := ↥(Uk ∩ Sk.position ⁻¹' {yl}))
    have hE_le : (∫ x in Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4),
        ‖Sk.meanCurvature x‖ ^ 2 ∂Sk.area) ≤ 1 / 2 := by
      have hmeas_le := Sk.meanCurvatureEnergyMeasure_le_two_curvatureEnergyMeasure
      have hsub : Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4) ⊆
          Sk.position ⁻¹' Metric.closedBall x_c (r + η / 2) :=
        inter_subset_right.trans (preimage_mono (Metric.ball_subset_closedBall.trans hball_sub))
      have h2 : Sk.curvatureEnergyMeasure (Metric.closedBall x_c (r + η / 2)) <
          ENNReal.ofReal (1 / 4) := (hφ (ψ l)).2.2.1
      have h3 : Sk.meanCurvatureEnergyMeasure (Metric.closedBall x_c (r + η / 2)) ≤
          ENNReal.ofReal (1 / 2) := by
        calc Sk.meanCurvatureEnergyMeasure (Metric.closedBall x_c (r + η / 2))
            ≤ ((2 : ℝ≥0∞) • Sk.curvatureEnergyMeasure) (Metric.closedBall x_c (r + η / 2)) :=
                hmeas_le _
          _ = (2 : ℝ≥0∞) * Sk.curvatureEnergyMeasure (Metric.closedBall x_c (r + η / 2)) := by simp
          _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) := by gcongr
          _ = ENNReal.ofReal (2 * (1 / 4)) := by
                rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num)]
          _ = ENNReal.ofReal (1 / 2) := by norm_num
      have hmc_eq : Sk.meanCurvatureEnergyMeasure (Metric.closedBall x_c (r + η / 2)) =
          ∫⁻ x in Sk.position ⁻¹' Metric.closedBall x_c (r + η / 2),
            ENNReal.ofReal (‖Sk.meanCurvature x‖ ^ 2) ∂Sk.area :=
        Sk.meanCurvatureEnergyMeasure_apply Metric.isClosed_closedBall.measurableSet
      have hlint : ∫⁻ x in Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4),
          ENNReal.ofReal (‖Sk.meanCurvature x‖ ^ 2) ∂Sk.area ≤ ENNReal.ofReal (1 / 2) :=
        (lintegral_mono_set hsub).trans (hmc_eq ▸ h3)
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Sk.continuous_meanCurvature.norm.pow 2).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have hdiv : (Real.pi / 2) ≤ Sk.area.real (Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4)) /
        (η / 4) ^ 2 := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h1 : (3 / 4 : ℝ) * Real.pi ≤ (1 - 1 / 4) * (Real.pi *
          ↑(Nat.card ↥(Uk ∩ Sk.position ⁻¹' {yl}))) := by nlinarith
      linarith
    have harea_ge : (Real.pi / 2) * (η / 4) ^ 2 ≤
        Sk.area.real (Uk ∩ Sk.position ⁻¹' Metric.ball yl (η / 4)) :=
      (le_div_iff₀ (sq_pos_of_pos hρ_pos)).mp hdiv
    have hfin_lim : Sk.area (D.compSet i k ∩ Sk.position ⁻¹' Metric.ball y_lim (η / 2)) ≠ ⊤ := by
      let _ : IsFiniteMeasureOnCompacts Sk.area := Sk.area_compact_finite
      exact ne_top_of_le_ne_top
        (Sk.proper.isCompact_preimage (isCompact_closedBall y_lim (η / 2))).measure_lt_top.ne
        (measure_mono (inter_subset_right.trans (preimage_mono Metric.ball_subset_closedBall)))
    exact harea_ge.trans (measureReal_mono
      (inter_subset_inter inter_subset_left (preimage_mono hball_sub_lim)) hfin_lim)
  have hmass_vague : VagueMeasureTendsto
      (fun k ↦ surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k)))
      atTop (surfaceVarifoldMass (D.sheetVarifold i)) := by
    have hshift := (D.tendsto_compSet i).surfaceVarifoldMass
    intro f hf hfc
    have ht := hshift f hf hfc
    rw [← tendsto_add_atTop_iff_nat (D.tailIdx i)]
    simpa [Nat.add_comm] using ht
  have hmass_apply : ∀ (k : ℕ) {B : Set E}, MeasurableSet B →
      surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k)) B =
        (S (D.diag k)).area (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' B) := by
    intro k B hB
    rw [ProperImmersedSurfaceSlice.mass_partVarifold,
      Measure.map_apply (S (D.diag k)).proper.continuous.measurable hB,
      Measure.restrict_apply ((S (D.diag k)).proper.continuous.measurable hB), inter_comm]
  let b : ContDiffBump y_lim :=
    { rIn := η / 2
      rOut := 3 * η / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hb_ae_zero : (b : E → ℝ) =ᵐ[surfaceVarifoldMass (D.sheetVarifold i)] 0 := by
    filter_upwards [Measure.support_mem_ae (μ := surfaceVarifoldMass (D.sheetVarifold i))] with z hz
    have hzD : z ∈ D.atlas.D i := (D.D_eq_support i).symm ▸ hz
    have hfar : η ≤ dist y_lim z := hy_lim_far z hzD
    rw [dist_comm] at hfar
    exact b.zero_of_le_dist (by change 3 * η / 4 ≤ dist z y_lim; linarith)
  have hlim_zero : ∫ x, b x ∂(surfaceVarifoldMass (D.sheetVarifold i)) = 0 := by
    rw [integral_congr_ae hb_ae_zero]
    simp
  let c_pos : ℝ := (Real.pi / 2) * (η / 4) ^ 2
  have hc_pos : 0 < c_pos := by positivity
  have ht_b : Tendsto (fun k ↦ ∫ x, b x ∂surfaceVarifoldMass
      ((S (D.diag k)).partVarifold (D.compSet i k))) atTop (𝓝 0) :=
    hlim_zero ▸ hmass_vague b b.continuous b.hasCompactSupport
  have hup_ev : ∀ᶠ k in atTop,
      (S (D.diag k)).area (D.compSet i k ∩ (S (D.diag k)).position ⁻¹'
        Metric.ball y_lim (η / 2)) < ENNReal.ofReal c_pos := by
    filter_upwards [ht_b.eventually (Iio_mem_nhds hc_pos)] with k hk
    let μk := surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k))
    have hfin_k : μk (Metric.closedBall y_lim (η / 2)) ≠ ⊤ := by
      dsimp only [μk]
      rw [hmass_apply k measurableSet_closedBall]
      let _ : IsFiniteMeasureOnCompacts (S (D.diag k)).area := (S (D.diag k)).area_compact_finite
      exact ne_top_of_le_ne_top
        ((S (D.diag k)).proper.isCompact_preimage (isCompact_closedBall y_lim (η / 2))).measure_lt_top.ne
        (measure_mono inter_subset_right)
    have hμk_ge : μk.real (Metric.closedBall y_lim (η / 2)) ≤ ∫ x, b x ∂μk := by
      have hind_int : Integrable ((Metric.closedBall y_lim (η / 2)).indicator (fun _ : E ↦ (1 : ℝ))) μk := by
        rw [integrable_indicator_iff measurableSet_closedBall]
        exact integrableOn_const (hs := hfin_k)
      have hb_int : Integrable (b : E → ℝ) μk := by
        have hfin_out : μk (Metric.closedBall y_lim (3 * η / 4)) ≠ ⊤ := by
          dsimp only [μk]
          rw [hmass_apply k measurableSet_closedBall]
          let _ : IsFiniteMeasureOnCompacts (S (D.diag k)).area := (S (D.diag k)).area_compact_finite
          exact ne_top_of_le_ne_top
            ((S (D.diag k)).proper.isCompact_preimage
              (isCompact_closedBall y_lim (3 * η / 4))).measure_lt_top.ne
            (measure_mono inter_subset_right)
        have hind_out : Integrable
            ((Metric.closedBall y_lim (3 * η / 4)).indicator (fun _ : E ↦ (1 : ℝ))) μk := by
          rw [integrable_indicator_iff measurableSet_closedBall]
          exact integrableOn_const (hs := hfin_out)
        refine hind_out.mono' b.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (b.nonneg' x)]
        by_cases hx : x ∈ Metric.closedBall y_lim (3 * η / 4)
        · simp only [Set.indicator_of_mem hx]; exact b.le_one
        · simp only [Set.indicator_of_notMem hx]
          have : 3 * η / 4 < dist x y_lim := by simpa [Metric.mem_closedBall, not_le] using hx
          rw [b.zero_of_le_dist this.le]
      calc μk.real (Metric.closedBall y_lim (η / 2))
          = ∫ x, (Metric.closedBall y_lim (η / 2)).indicator (fun _ : E ↦ (1 : ℝ)) x ∂μk := by
              simp [integral_indicator_const _ measurableSet_closedBall]
        _ ≤ ∫ x, b x ∂μk := by
              refine integral_mono hind_int hb_int fun x ↦ ?_
              by_cases hx : x ∈ Metric.closedBall y_lim (η / 2)
              · simp only [Set.indicator_of_mem hx]; rw [b.one_of_mem_closedBall hx]
              · simp only [Set.indicator_of_notMem hx]; exact b.nonneg' x
    have hlt : μk.real (Metric.closedBall y_lim (η / 2)) < c_pos := hμk_ge.trans_lt hk
    calc (S (D.diag k)).area (D.compSet i k ∩ (S (D.diag k)).position ⁻¹'
            Metric.ball y_lim (η / 2))
        ≤ μk (Metric.closedBall y_lim (η / 2)) := by
            dsimp only [μk]; rw [hmass_apply k measurableSet_closedBall]
            exact measure_mono (inter_subset_inter_right _ (preimage_mono Metric.ball_subset_closedBall))
      _ = ENNReal.ofReal (μk.real (Metric.closedBall y_lim (η / 2))) := by
            rw [measureReal_def, ENNReal.ofReal_toReal hfin_k]
      _ < ENNReal.ofReal c_pos := (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hlt
  have hup_sub : ∀ᶠ l in atTop,
      (S (D.diag (φ (ψ l)))).area
        (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
          Metric.ball y_lim (η / 2)) < ENNReal.ofReal c_pos :=
    (hφ_mono.comp hψ_mono).tendsto_atTop.eventually hup_ev
  obtain ⟨l, hlo, hhi⟩ := (hlow_ev.and hup_sub).exists
  have hfin_l : (S (D.diag (φ (ψ l)))).area
      (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
        Metric.ball y_lim (η / 2)) ≠ ⊤ :=
    ne_top_of_lt (hhi.trans_le le_top)
  have hlo' : ENNReal.ofReal c_pos ≤ (S (D.diag (φ (ψ l)))).area
      (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
        Metric.ball y_lim (η / 2)) := by
    calc ENNReal.ofReal c_pos
        ≤ ENNReal.ofReal ((S (D.diag (φ (ψ l)))).area.real
            (D.compSet i (φ (ψ l)) ∩ (S (D.diag (φ (ψ l)))).position ⁻¹'
              Metric.ball y_lim (η / 2))) := ENNReal.ofReal_le_ofReal hlo
      _ = _ := by rw [measureReal_def, ENNReal.ofReal_toReal hfin_l]
  exact not_lt_of_ge hlo' hhi

end LocalHelpers

section MainTheorem

variable {M E : Type*}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1600000 in
/-- **Uniform limit-plane and moving-normal retraction patch** around any point
`y₀ ∈ range (D.atlas.ιMap i₀)` with `Λ {D.atlas.immersion y₀} < ENNReal.ofReal (1 / 4)`.

Returns a local `C^∞` normal retraction `(U_ret, t_ret, r_ret)`, the tangent plane
`T₀ : SurfacePlane E` spanned by an orthonormal 2-frame `e₀ : Fin 2 → E` in `P₀ : Submodule ℝ E`
with `b_iso : P₀ ≃ₗᵢ[ℝ] ℂ` and `coord : P₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`, a local `C^∞` limit
projection chart `e_φ₀ : OpenPartialHomeomorph D.atlas.manifold P₀`, a radius `ρ₀ > 0`, and an
open neighborhood `W_y₀` of `y₀` such that the Lipschitz graph bound, retraction derivative bound,
normal-fiber tilt bound, retraction Lipschitz bound, projection-chart inclusion, low-tilt area
lower bound, Hausdorff closeness to `D.atlas.D i₀`, sphere projection separation, and retraction
closeness hold for the prescribed positive tilt cutoff `τ` with smoothing fixed at `1/256`,
uniformly over every center `y_c ∈ W_y₀` and every scale `r ∈ Ioc 0 ρ₀`. -/
public theorem exists_limit_plane_and_normalRetraction_patch_of_pos
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (Λ : Measure E) [Λ.Regular]
    (hΛ_vague : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    (y₀ : D.atlas.manifold) (i₀ : D.atlas.ι) (hy₀ : y₀ ∈ range (D.atlas.ιMap i₀))
    (hSmall : Λ {D.atlas.immersion y₀} < ENNReal.ofReal (1 / 4)) {τ : ℝ} (hτ : 0 < τ) :
    let x₀ := D.atlas.immersion y₀
    ∃ (U_ret : Set D.atlas.manifold) (t_ret : Set E) (r_ret : E → D.atlas.manifold)
      (T₀ : SurfacePlane E) (e₀ : Fin 2 → E) (P₀ : Submodule ℝ E)
      (b_iso : P₀ ≃ₗᵢ[ℝ] ℂ) (coord : P₀ ≃ₗᵢ[ℝ] E2)
      (e_φ₀ : OpenPartialHomeomorph D.atlas.manifold P₀)
      (ρ₀ : ℝ) (W_y₀ : Set D.atlas.manifold),
      -- Moving-normal retraction properties
      IsOpen U_ret ∧ y₀ ∈ U_ret ∧ IsOpen t_ret ∧ x₀ ∈ t_ret ∧
      D.atlas.immersion '' U_ret ⊆ t_ret ∧
      ContMDiffOn 𝓘(ℝ, E) IP ∞ r_ret t_ret ∧
      (∀ y ∈ U_ret, r_ret (D.atlas.immersion y) = y) ∧
      (∀ z ∈ t_ret, r_ret z ∈ U_ret ∧
        z - D.atlas.immersion (r_ret z) ∈ TauCeti.normalSubspace IP D.atlas.immersion (r_ret z)) ∧
      -- Tangent plane, frame, and linear isometries
      Orthonormal ℝ e₀ ∧ Submodule.span ℝ (range e₀) = P₀ ∧ P₀.starProjection = T₀.val ∧
      (∀ i : Fin 2, (b_iso.symm (Complex.orthonormalBasisOneI i) : E) = e₀ i) ∧
      (∀ i : Fin 2, (coord.symm (EuclideanSpace.single i 1) : E) = e₀ i) ∧
      0 < ρ₀ ∧ IsOpen W_y₀ ∧ y₀ ∈ W_y₀ ∧
      W_y₀ ⊆ e_φ₀.source ∧ D.atlas.immersion '' W_y₀ ⊆ Metric.ball x₀ (ρ₀ / 4) ∧
      -- (a) Ball containment in tubular retraction domain and chart window
      Metric.ball x₀ (4 * ρ₀) ⊆ t_ret ∩ D.atlas.U i₀ ∧
      -- (b) `(1 / 8)`-Lipschitz graph property of `D.atlas.D i₀` over `P₀`
      (∀ z₁ ∈ D.atlas.D i₀ ∩ Metric.ball x₀ (4 * ρ₀),
        ∀ z₂ ∈ D.atlas.D i₀ ∩ Metric.ball x₀ (4 * ρ₀),
          ‖z₁ - z₂‖ ≤ (9 / 8 : ℝ) * ‖P₀.orthogonalProjectionOnto (z₁ - z₂)‖) ∧
      -- (c) Retraction derivative, normal-fiber tilt, and projected Lipschitz bound
      fderiv ℝ (D.atlas.immersion ∘ r_ret) x₀ = T₀.val ∧
      (∀ z ∈ Metric.ball x₀ (4 * ρ₀),
        ‖fderiv ℝ (D.atlas.immersion ∘ r_ret) z - T₀.val‖ ≤ 1 / 32) ∧
      (∀ z ∈ Metric.ball x₀ (4 * ρ₀),
        ∀ n ∈ TauCeti.normalSubspace IP D.atlas.immersion (r_ret z),
          ‖P₀.orthogonalProjectionOnto n‖ ≤ (1 / 16 : ℝ) * ‖n‖) ∧
      (∀ z₁ ∈ Metric.ball x₀ (3 * ρ₀), ∀ z₂ ∈ Metric.ball x₀ (3 * ρ₀),
        dist (P₀.orthogonalProjectionOnto (D.atlas.immersion (r_ret z₁)))
          (P₀.orthogonalProjectionOnto (D.atlas.immersion (r_ret z₂))) ≤
          (33 / 32 : ℝ) * dist z₁ z₂) ∧
      -- (d) Local `C^∞` limit projection chart
      y₀ ∈ e_φ₀.source ∧
      e_φ₀.source ⊆ U_ret ∩ range (D.atlas.ιMap i₀) ∩
        D.atlas.immersion ⁻¹' Metric.ball x₀ (4 * ρ₀) ∧
      Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀) ⊆ e_φ₀.target ∧
      EqOn e_φ₀ (P₀.orthogonalProjectionOnto ∘ D.atlas.immersion) e_φ₀.source ∧
      ContMDiffOn IP 𝓘(ℝ, P₀) ∞ e_φ₀ e_φ₀.source ∧
      ContMDiffOn 𝓘(ℝ, P₀) IP ∞ e_φ₀.symm e_φ₀.target ∧
      (∀ u₁ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀),
        ∀ u₂ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀),
          ‖D.atlas.immersion (e_φ₀.symm u₁) - D.atlas.immersion (e_φ₀.symm u₂)‖ ≤
            2 * ‖u₁ - u₂‖) ∧
      (∀ z ∈ Metric.ball x₀ (3 * ρ₀), r_ret z ∈ e_φ₀.source) ∧
      -- (e) Uniform low-tilt area, Hausdorff closeness, sphere separation, and retraction closeness
      (∀ y_c ∈ W_y₀, ∀ r ∈ Ioc (0 : ℝ) ρ₀,
        let x_c := D.atlas.immersion y_c
        Metric.closedBall x_c (3 * r) ⊆ Metric.ball x₀ (4 * ρ₀) ∧
        Metric.ball (P₀.orthogonalProjectionOnto x_c) r ⊆ e_φ₀.target ∧
        (∀ z ∈ Metric.closedBall x_c (3 * r), r_ret z ∈ e_φ₀.source) ∧
        (∀ᶠ k in atTop,
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * (r / 4) ^ 2) ≤
            (S (D.diag k)).area
              (D.compSet i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x_c (r / 4) ∩
                {z | (S (D.diag k)).gaussTilt e₀ (1 / 256) z < τ})) ∧
        (∀ η > 0, ∀ᶠ k in atTop, ∀ m ∈ D.compSet i₀ k,
          (S (D.diag k)).position m ∈ Metric.closedBall x_c (3 * r) →
          ∃ z ∈ D.atlas.D i₀, dist ((S (D.diag k)).position m) z < η) ∧
        (∀ᶠ k in atTop, ∀ y ∈ Metric.ball x_c (r / 4), ∀ u ∈ Ioo (1 : ℝ) 2,
          ∀ m ∈ D.compSet i₀ k,
            (S (D.diag k)).position m ∈ Metric.sphere y (r * u) →
            r / 2 < dist (P₀.orthogonalProjectionOnto ((S (D.diag k)).position m))
              (P₀.orthogonalProjectionOnto x_c)) ∧
        (∀ ε' > 0, ∀ᶠ k in atTop, ∀ m ∈ D.compSet i₀ k,
          (S (D.diag k)).position m ∈ Metric.closedBall x_c (3 * r) →
          dist (D.atlas.immersion (r_ret ((S (D.diag k)).position m)))
            ((S (D.diag k)).position m) < ε')) := by
  classical
  intro x₀
  -- Step 1: Extract sheet coordinate `a₀ ∈ V i₀` and the moving-normal retraction `(U_ret, t_ret, r_ret)`.
  obtain ⟨a₀, ha₀_eq⟩ := hy₀
  let _ : Nonempty ↥(D.atlas.V i₀) := ⟨a₀⟩
  let G₀ : Plane → E := D.atlas.G i₀
  let V₀ : Set Plane := D.atlas.V i₀
  let p₀ : E →L[ℝ] Plane := D.atlas.p i₀
  have hchart₀ := D.atlas.chart i₀
  have hG₀_sm : ContDiffOn ℝ ∞ G₀ V₀ := D.atlas.smooth i₀
  have hV₀_open : IsOpen V₀ := D.atlas.isOpen_V i₀
  have hx₀_eq : G₀ a₀.val = x₀ := by
    change D.atlas.G i₀ a₀.val = D.atlas.immersion y₀
    rw [← ha₀_eq, D.atlas.immersion_comp_ιMap]
  have hx₀_mem : x₀ ∈ D.atlas.D i₀ ∩ D.atlas.U i₀ :=
    hx₀_eq ▸ (hchart₀.regular.2.2 a₀.val a₀.property).1
  have hp₀_x₀ : p₀ x₀ = a₀.val := by
    rw [← hx₀_eq]
    exact hchart₀.2.2.2.1 a₀.val a₀.property
  obtain ⟨U_ret, hU_ret_open, hy₀_ret, t_ret, ht_ret_open, hx₀_t_ret, himg_ret,
      r_ret, hr_ret_sm, hleft_ret, hnorm_ret⟩ :=
    exists_normalRetraction_atlas_immersion D.atlas y₀
  -- Step 2: Limit tangent plane `P₀`, orthonormal 2-frame `e₀`, `T₀`, `b_iso`, `coord`.
  have hG₀_inj : Injective (fderiv ℝ G₀ a₀.val) :=
    (hchart₀.regular.2.2 a₀.val a₀.property).2.2.1
  have hG₀_li : LinearIndependent ℝ (fun i ↦ fderiv ℝ G₀ a₀.val (frame i)) :=
    (hchart₀.regular.2.2 a₀.val a₀.property).2.2.2
  let P₀ : Submodule ℝ E := LinearMap.range (fderiv ℝ G₀ a₀.val).toLinearMap
  have hdim_P₀ : Module.finrank ℝ P₀ = 2 := by
    rw [LinearMap.finrank_range_of_inj hG₀_inj]
    simp
  let T₀ : SurfacePlane E := SurfacePlane.ofSubmodule P₀ hdim_P₀
  let bP : OrthonormalBasis (Fin 2) ℝ P₀ := (stdOrthonormalBasis ℝ P₀).reindex (finCongr hdim_P₀)
  let e₀ : Fin 2 → E := fun i ↦ (bP i : E)
  have he₀_ortho : Orthonormal ℝ e₀ :=
    bP.orthonormal.comp_linearIsometry P₀.subtypeₗᵢ
  have he₀_span : Submodule.span ℝ (range e₀) = P₀ := by
    have h1 : range e₀ = (P₀.subtype : P₀ →ₗ[ℝ] E) '' range bP := by
      ext v; simp [e₀]
    rw [h1, ← Submodule.map_span, show range bP = range bP.toBasis from rfl,
      bP.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]
  let b_iso : P₀ ≃ₗᵢ[ℝ] ℂ := bP.repr.trans Complex.orthonormalBasisOneI.repr.symm
  let coord : P₀ ≃ₗᵢ[ℝ] E2 := bP.repr
  let π₀ : E →L[ℝ] P₀ := P₀.orthogonalProjectionOnto
  have hπ₀_apply_mem : ∀ v ∈ P₀, (π₀ v : E) = v := fun v hv ↦ by
    change (P₀.starProjection v : E) = v
    exact Submodule.starProjection_eq_self_iff.mpr hv
  have hπ₀_norm_le : ∀ v : E, ‖π₀ v‖ ≤ ‖v‖ := fun v ↦
    P₀.norm_starProjection_apply_le v
  have hT₀_norm_le : ∀ v : E, ‖T₀.val v‖ ≤ ‖v‖ := fun v ↦
    P₀.norm_starProjection_apply_le v
  have hT₀_eq_chartPlane : T₀ = chartSurfacePlane G₀ a₀.val hG₀_li := by
    apply Subtype.ext
    change P₀.starProjection = (Submodule.span ℝ (range fun i ↦ fderiv ℝ G₀ a₀.val (frame i))).starProjection
    congr 1
    have hspan_eq : Submodule.span ℝ (range fun i ↦ fderiv ℝ G₀ a₀.val (frame i)) = P₀ := by
      rw [Set.range_comp' (fderiv ℝ G₀ a₀.val) frame]
      change Submodule.span ℝ ((fderiv ℝ G₀ a₀.val).toLinearMap '' range frame) = _
      rw [← Submodule.map_span, show frame = ⇑(Module.Basis.finTwoProd ℝ) by
        funext j; fin_cases j <;> simp, (Module.Basis.finTwoProd ℝ).span_eq, Submodule.map_top]
    exact hspan_eq.symm
  -- Step 3: Smooth sheet varifold chart around `x₀` and open low-tilt neighborhood `O_tilt`.
  have hx₀_supp : x₀ ∈ (surfaceVarifoldMass (D.sheetVarifold i₀)).support ∩ D.atlas.U i₀ := by
    rwa [← D.D_eq_support i₀]
  obtain ⟨U_ch, p_ch, V_ch, G_ch, _, hch, hx₀_ch, hU_ch_sub, _, _, _, _, _, htan_ch, hMass_ch,
      hMark_ch⟩ := D.smooth_graph_at i₀ x₀ hx₀_mem
  obtain ⟨ha_ch_x₀, hG_ch_x₀⟩ := hch.regular.1 x₀ hx₀_ch
  let Q_ch : SurfacePlane E := chartSurfacePlane G_ch (p_ch x₀) (hch.regular.2.2 (p_ch x₀) ha_ch_x₀).2.2.2
  have hT₀_strong : HasStrongSurfaceTangent (surfaceVarifoldMass (D.sheetVarifold i₀)).support x₀ T₀ := by
    rw [← D.D_eq_support i₀, ← hx₀_eq, hT₀_eq_chartPlane]
    exact hchart₀.strong_tangent a₀.property
  have hQ_ch_eq : Q_ch = T₀ := by
    have h1 := (htan_ch (p_ch x₀) ha_ch_x₀ T₀).mp (by rwa [hG_ch_x₀])
    exact h1.symm
  have hT₀_tilt_zero : gaussTiltScore e₀ (1 / 256) T₀.val = 0 := by
    rw [gaussTiltScore_eq_zero_iff e₀ (by norm_num : (0 : ℝ) < 1 / 256)]
    intro i
    change P₀.starProjection (e₀ i) = e₀ i
    exact Submodule.starProjection_eq_self_iff.mpr (bP i).property
  let T_half_open : Set (SurfacePlane E) :=
    {Q : SurfacePlane E | gaussTiltScore e₀ (1 / 256) Q.val < τ / 2}
  have hT_half_open : IsOpen T_half_open :=
    isOpen_lt ((contDiff_gaussTiltScore e₀ (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
      continuous_subtype_val) continuous_const
  let W_V_ch : Set V_ch := hch.marked ⁻¹' (univ ×ˢ T_half_open)
  have hWV_ch_open : IsOpen W_V_ch :=
    (isOpen_univ.prod hT_half_open).preimage hch.continuous_marked
  have ha_ch_mem : (⟨p_ch x₀, ha_ch_x₀⟩ : V_ch) ∈ W_V_ch := by
    change (hch.marked ⟨p_ch x₀, ha_ch_x₀⟩).1 ∈ univ ∧
      gaussTiltScore e₀ (1 / 256) Q_ch.val < τ / 2
    exact ⟨trivial, by rw [hQ_ch_eq, hT₀_tilt_zero]; exact half_pos hτ⟩
  let O_tilt : Set E := U_ch ∩ p_ch ⁻¹' (Subtype.val '' W_V_ch)
  have hO_tilt_open : IsOpen O_tilt :=
    hch.1.inter ((hch.2.1.isOpenMap_subtype_val _ hWV_ch_open).preimage p_ch.continuous)
  have hx₀_Otilt : x₀ ∈ O_tilt := ⟨hx₀_ch.2, ⟨⟨p_ch x₀, ha_ch_x₀⟩, ha_ch_mem, rfl⟩⟩
  -- Step 4: Local inverse function theorem for `ψ₀ := π₀ ∘ G₀ : Plane → P₀` at `a₀.val`.
  let ψ₀ : Plane → P₀ := π₀ ∘ G₀
  have hψ₀_sm : ContDiffOn ℝ ∞ ψ₀ V₀ :=
    π₀.contDiff.comp_contDiffOn hG₀_sm
  have hG₀_fd : HasFDerivAt G₀ (fderiv ℝ G₀ a₀.val) a₀.val :=
    ((hG₀_sm.contDiffAt (hV₀_open.mem_nhds a₀.property)).differentiableAt (by simp)).hasFDerivAt
  let L₀ : Plane →L[ℝ] P₀ := π₀.comp (fderiv ℝ G₀ a₀.val)
  have hψ₀_fd : HasFDerivAt ψ₀ L₀ a₀.val := π₀.hasFDerivAt.comp a₀.val hG₀_fd
  have hL₀_inj : Injective L₀ := by
    intro u₁ u₂ h
    have hval : (L₀ u₁ : E) = (L₀ u₂ : E) := congrArg Subtype.val h
    have h1 : (L₀ u₁ : E) = fderiv ℝ G₀ a₀.val u₁ :=
      hπ₀_apply_mem _ ⟨u₁, rfl⟩
    have h2 : (L₀ u₂ : E) = fderiv ℝ G₀ a₀.val u₂ :=
      hπ₀_apply_mem _ ⟨u₂, rfl⟩
    exact hG₀_inj (by rw [← h1, ← h2, hval])
  have hrank_eq : Module.finrank ℝ Plane = Module.finrank ℝ P₀ := by
    rw [hdim_P₀]; simp
  let L₀_equiv : Plane ≃L[ℝ] P₀ :=
    (LinearEquiv.ofBijective L₀.toLinearMap
      ⟨hL₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mp hL₀_inj⟩).toContinuousLinearEquiv
  have hL₀_coe : (L₀_equiv : Plane →L[ℝ] P₀) = L₀ := ContinuousLinearMap.ext fun _ ↦ rfl
  have hψ₀_strict : HasStrictFDerivAt ψ₀ (L₀_equiv : Plane →L[ℝ] P₀) a₀.val := by
    rw [hL₀_coe]
    exact (hψ₀_sm.contDiffAt (hV₀_open.mem_nhds a₀.property)).hasStrictFDerivAt hψ₀_fd (by simp)
  let e_ψ_raw : OpenPartialHomeomorph Plane P₀ := hψ₀_strict.toOpenPartialHomeomorph ψ₀
  let S_ret_plane : Set Plane := Subtype.val '' (D.atlas.ιMap i₀ ⁻¹' U_ret)
  have hS_ret_open : IsOpen S_ret_plane :=
    hV₀_open.isOpenEmbedding_subtypeVal.isOpenMap _
      (hU_ret_open.preimage (D.atlas.ιMap_continuous i₀))
  have ha₀_S_ret : a₀.val ∈ S_ret_plane := ⟨a₀, by simpa [ha₀_eq] using hy₀_ret, rfl⟩
  let S_inv_plane : Set Plane :=
    {a ∈ V₀ | Injective (fderiv ℝ ψ₀ a)}
  have hS_inv_open : IsOpen S_inv_plane := by
    have hcont_fd : ContinuousOn (fderiv ℝ ψ₀) V₀ :=
      hψ₀_sm.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
    have hopen_inj : IsOpen {L : Plane →L[ℝ] P₀ | Injective L} :=
      ContinuousLinearMap.isOpen_injective
    exact hcont_fd.isOpen_inter_preimage hV₀_open hopen_inj
  have ha₀_S_inv : a₀.val ∈ S_inv_plane := ⟨a₀.property, by rw [hψ₀_fd.fderiv]; exact hL₀_inj⟩
  let S₀ : Set Plane := e_ψ_raw.source ∩ S_ret_plane ∩ S_inv_plane
  have hS₀_open : IsOpen S₀ := (e_ψ_raw.open_source.inter hS_ret_open).inter hS_inv_open
  have ha₀_S₀ : a₀.val ∈ S₀ := ⟨⟨hψ₀_strict.mem_toOpenPartialHomeomorph_source, ha₀_S_ret⟩, ha₀_S_inv⟩
  let e_ψ : OpenPartialHomeomorph Plane P₀ := e_ψ_raw.restr S₀
  have he_ψ_src : e_ψ.source = S₀ := by
    ext a; simp only [e_ψ, OpenPartialHomeomorph.restr_source, hS₀_open.interior_eq, mem_inter_iff]
    exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨ha.1.1, ha⟩⟩
  have he_ψ_apply : ∀ a ∈ e_ψ.source, e_ψ a = ψ₀ a := fun _ _ ↦ rfl
  have he_ψ_sub_V₀ : e_ψ.source ⊆ V₀ := by
    rw [he_ψ_src]
    exact inter_subset_right.trans (fun _ h ↦ h.1)
  have he_ψ_ret : ∀ a ∈ e_ψ.source, ∀ ha : a ∈ V₀, D.atlas.ιMap i₀ ⟨a, ha⟩ ∈ U_ret := by
    intro a ha haV
    rw [he_ψ_src] at ha
    obtain ⟨b, hb, hba⟩ := ha.1.2
    have heq : b = ⟨a, haV⟩ := Subtype.ext hba
    exact heq ▸ hb
  have hπ₀_x₀_tgt : π₀ x₀ ∈ e_ψ.target := by
    have := e_ψ.map_source (he_ψ_src.symm ▸ ha₀_S₀)
    simpa [he_ψ_apply _ (he_ψ_src.symm ▸ ha₀_S₀), ψ₀, hx₀_eq] using this
  have he_ψ_symm_sm : ContDiffOn ℝ ∞ e_ψ.symm e_ψ.target := by
    intro u hu
    let a := e_ψ.symm u
    have ha_src : a ∈ e_ψ.source := e_ψ.map_target hu
    have ha_inv : a ∈ S_inv_plane := (he_ψ_src ▸ ha_src).2
    have ha_V₀ : a ∈ V₀ := ha_inv.1
    have hψa : ψ₀ a = u := by
      have := e_ψ.right_inv hu
      rwa [he_ψ_apply a ha_src] at this
    have hψa_cd : ContDiffAt ℝ ∞ ψ₀ a := hψ₀_sm.contDiffAt (hV₀_open.mem_nhds ha_V₀)
    let La : Plane ≃L[ℝ] P₀ :=
      (LinearEquiv.ofBijective (fderiv ℝ ψ₀ a).toLinearMap
        ⟨ha_inv.2,
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mp ha_inv.2⟩).toContinuousLinearEquiv
    have hLa_coe : (La : Plane →L[ℝ] P₀) = fderiv ℝ ψ₀ a := ContinuousLinearMap.ext fun _ ↦ rfl
    have hfd_a : HasFDerivAt ψ₀ (La : Plane →L[ℝ] P₀) a := by
      rw [hLa_coe]
      exact (hψa_cd.differentiableAt (by simp)).hasFDerivAt
    have hstr_a : HasStrictFDerivAt ψ₀ (La : Plane →L[ℝ] P₀) a :=
      hψa_cd.hasStrictFDerivAt hfd_a (by simp)
    have hloc_cd : ContDiffAt ℝ ∞ (hstr_a.localInverse ψ₀ La a) u := by
      rw [← hψa]
      exact hψa_cd.to_localInverse (f := ψ₀) (f' := La) hfd_a (by simp)
    have hloc_eq : e_ψ.symm =ᶠ[𝓝 u] hstr_a.localInverse ψ₀ La a := by
      have hc_symm : ContinuousAt e_ψ.symm u := e_ψ.continuousOn_symm.continuousAt (e_ψ.open_target.mem_nhds hu)
      have hleft := hstr_a.eventually_left_inverse
      filter_upwards [e_ψ.open_target.mem_nhds hu, hc_symm.eventually hleft] with v hv hv_left
      have hψv : ψ₀ (e_ψ.symm v) = v := by
        have := e_ψ.right_inv hv
        rwa [he_ψ_apply _ (e_ψ.map_target hv)] at this
      have h1 : hstr_a.localInverse ψ₀ La a (ψ₀ (e_ψ.symm v)) = e_ψ.symm v := hv_left
      rw [hψv] at h1
      exact h1.symm
    exact (hloc_cd.congr_of_eventuallyEq hloc_eq).contDiffWithinAt
  -- Step 5: Graph map `H := G₀ ∘ e_ψ.symm : P₀ → E` has `fderiv ℝ H (π₀ x₀) = P₀.subtypeL`.
  let H : P₀ → E := G₀ ∘ e_ψ.symm
  have hH_sm : ContDiffOn ℝ ∞ H e_ψ.target :=
    hG₀_sm.comp he_ψ_symm_sm (fun u hu ↦ he_ψ_sub_V₀ (e_ψ.map_target hu))
  have hH_proj : ∀ u ∈ e_ψ.target, π₀ (H u) = u := by
    intro u hu
    have := e_ψ.right_inv hu
    rwa [he_ψ_apply _ (e_ψ.map_target hu)] at this
  have hsymm_x₀ : e_ψ.symm (π₀ x₀) = a₀.val := by
    have ha := he_ψ_src.symm ▸ ha₀_S₀
    have h1 : e_ψ a₀.val = π₀ x₀ := by rw [he_ψ_apply a₀.val ha]; simp [ψ₀, hx₀_eq]
    rw [← h1]
    exact e_ψ.left_inv ha
  have hH_x₀ : H (π₀ x₀) = x₀ := by
    dsimp only [H, Function.comp_apply]
    rw [hsymm_x₀, hx₀_eq]
  have hH_fd_x₀ : HasFDerivAt H P₀.subtypeL (π₀ x₀) := by
    have hfd_symm : HasFDerivAt e_ψ.symm (L₀_equiv.symm : P₀ →L[ℝ] Plane) (π₀ x₀) := by
      have h1 : HasFDerivAt e_ψ (L₀_equiv : Plane →L[ℝ] P₀) a₀.val :=
        hψ₀_strict.hasFDerivAt.congr_of_eventuallyEq
          (Eventually.mono (e_ψ.open_source.mem_nhds (he_ψ_src.symm ▸ ha₀_S₀)) fun a ha ↦
            he_ψ_apply a ha)
      have hsymm_eq : (e_ψ.symm : P₀ → Plane) =ᶠ[𝓝 (π₀ x₀)]
          hψ₀_strict.localInverse ψ₀ L₀_equiv a₀.val := by
        have hc : Tendsto e_ψ.symm (𝓝 (π₀ x₀)) (𝓝 a₀.val) := by
          have h0 := e_ψ.continuousOn_symm.continuousAt (e_ψ.open_target.mem_nhds hπ₀_x₀_tgt)
          rwa [ContinuousAt, hsymm_x₀] at h0
        filter_upwards [e_ψ.open_target.mem_nhds hπ₀_x₀_tgt,
          hc.eventually hψ₀_strict.eventually_left_inverse] with v hv hv_left
        have hψv : ψ₀ (e_ψ.symm v) = v := by
          have := e_ψ.right_inv hv
          rwa [he_ψ_apply _ (e_ψ.map_target hv)] at this
        have hinv : hψ₀_strict.localInverse ψ₀ L₀_equiv a₀.val (ψ₀ (e_ψ.symm v)) = e_ψ.symm v := hv_left
        rw [hψv] at hinv
        exact hinv.symm
      have hloc_fd : HasFDerivAt (hψ₀_strict.localInverse ψ₀ L₀_equiv a₀.val)
          (L₀_equiv.symm : P₀ →L[ℝ] Plane) (π₀ x₀) := by
        have heq : ψ₀ a₀.val = π₀ x₀ := by simp [ψ₀, hx₀_eq]
        rw [← heq]
        exact hψ₀_strict.to_localInverse.hasFDerivAt
      exact hloc_fd.congr_of_eventuallyEq hsymm_eq
    have hcomp := (show HasFDerivAt G₀ (fderiv ℝ G₀ a₀.val) (e_ψ.symm (π₀ x₀)) by
      rwa [hsymm_x₀]).comp (π₀ x₀) hfd_symm
    have hL_eq : (fderiv ℝ G₀ a₀.val).comp (L₀_equiv.symm : P₀ →L[ℝ] Plane) = P₀.subtypeL := by
      ext v
      have hmem : fderiv ℝ G₀ a₀.val (L₀_equiv.symm v) ∈ P₀ := ⟨L₀_equiv.symm v, rfl⟩
      have h1 : π₀ (fderiv ℝ G₀ a₀.val (L₀_equiv.symm v)) = v := by
        change L₀ (L₀_equiv.symm v) = v
        change L₀_equiv (L₀_equiv.symm v) = v
        exact L₀_equiv.apply_symm_apply v
      have h2 := hπ₀_apply_mem _ hmem
      rw [h1] at h2
      exact h2.symm
    rwa [hL_eq] at hcomp
  -- Choose `δ_H > 0` so `ball (π₀ x₀) δ_H ⊆ e_ψ.target` and `‖fderiv ℝ H u - P₀.subtypeL‖ ≤ 1 / 16`.
  have hH_fd_cont : ContinuousAt (fderiv ℝ H) (π₀ x₀) :=
    (hH_sm.continuousOn_fderiv_of_isOpen e_ψ.open_target (by simp)).continuousAt
      (e_ψ.open_target.mem_nhds hπ₀_x₀_tgt)
  have hH_fd_small_ev : ∀ᶠ u in 𝓝 (π₀ x₀), ‖fderiv ℝ H u - P₀.subtypeL‖ < 1 / 16 := by
    have hbi (i : Fin 2) : ∀ᶠ u in 𝓝 (π₀ x₀), ‖fderiv ℝ H u (bP i) - (bP i : E)‖ < 1 / 32 := by
      have hc : ContinuousAt (fun u : P₀ ↦ fderiv ℝ H u (bP i)) (π₀ x₀) :=
        hH_fd_cont.clm_apply continuousAt_const
      have h0 : fderiv ℝ H (π₀ x₀) (bP i) = (bP i : E) := by rw [hH_fd_x₀.fderiv]; rfl
      filter_upwards [Metric.tendsto_nhds.mp (h0 ▸ hc.tendsto) (1 / 32) (by norm_num)] with u hu
      rwa [dist_eq_norm] at hu
    filter_upwards [hbi 0, hbi 1] with u h0 h1
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤
      ‖fderiv ℝ H u (bP 0) - (bP 0 : E)‖ + ‖fderiv ℝ H u (bP 1) - (bP 1 : E)‖) fun v ↦ ?_)
      (by linarith)
    have hv : v = ⟪bP 0, v⟫_ℝ • bP 0 + ⟪bP 1, v⟫_ℝ • bP 1 := by
      simpa only [Fin.sum_univ_two] using (bP.sum_repr' v).symm
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    calc ‖⟪bP 0, v⟫_ℝ • (fderiv ℝ H u - P₀.subtypeL) (bP 0) +
            ⟪bP 1, v⟫_ℝ • (fderiv ℝ H u - P₀.subtypeL) (bP 1)‖
        ≤ ‖⟪bP 0, v⟫_ℝ • (fderiv ℝ H u - P₀.subtypeL) (bP 0)‖ +
            ‖⟪bP 1, v⟫_ℝ • (fderiv ℝ H u - P₀.subtypeL) (bP 1)‖ := norm_add_le _ _
      _ = |⟪bP 0, v⟫_ℝ| * ‖fderiv ℝ H u (bP 0) - (bP 0 : E)‖ +
            |⟪bP 1, v⟫_ℝ| * ‖fderiv ℝ H u (bP 1) - (bP 1 : E)‖ := by
            simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v‖ * ‖fderiv ℝ H u (bP 0) - (bP 0 : E)‖ +
            ‖v‖ * ‖fderiv ℝ H u (bP 1) - (bP 1 : E)‖ := by
            gcongr
            · simpa [bP.orthonormal.norm_eq_one 0] using abs_real_inner_le_norm (bP 0) v
            · simpa [bP.orthonormal.norm_eq_one 1] using abs_real_inner_le_norm (bP 1) v
      _ = (‖fderiv ℝ H u (bP 0) - (bP 0 : E)‖ + ‖fderiv ℝ H u (bP 1) - (bP 1 : E)‖) * ‖v‖ := by
            ring
  obtain ⟨δ_H, hδ_H_pos, hδ_H_sub, hδ_H_bd⟩ :=
    let ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (e_ψ.open_target.mem_nhds hπ₀_x₀_tgt) hH_fd_small_ev)
    (⟨δ, hδ, fun {_} hu ↦ (hsub hu).1, fun {_} hu ↦ (hsub hu).2.le⟩ :
      ∃ δ > 0, (∀ {u}, u ∈ Metric.ball (π₀ x₀) δ → u ∈ e_ψ.target) ∧
        (∀ {u}, u ∈ Metric.ball (π₀ x₀) δ → ‖fderiv ℝ H u - P₀.subtypeL‖ ≤ 1 / 16))
  have hH_diff_lip : ∀ u₁ ∈ Metric.ball (π₀ x₀) δ_H, ∀ u₂ ∈ Metric.ball (π₀ x₀) δ_H,
      ‖(H u₁ - (u₁ : E)) - (H u₂ - (u₂ : E))‖ ≤ (1 / 16 : ℝ) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    exact norm_sub_le_of_fderiv_sub_le_on_ball (by norm_num)
      (fun _ hu ↦ (hH_sm.contDiffAt (e_ψ.open_target.mem_nhds (hδ_H_sub hu))).differentiableAt (by simp))
      (fun _ hu ↦ hδ_H_bd hu) hu₁ hu₂
  have hH_lip : ∀ u₁ ∈ Metric.ball (π₀ x₀) δ_H, ∀ u₂ ∈ Metric.ball (π₀ x₀) δ_H,
      ‖H u₁ - H u₂‖ ≤ (9 / 8 : ℝ) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hdiff := hH_diff_lip u₁ hu₁ u₂ hu₂
    have heq : H u₁ - H u₂ = ((u₁ - u₂ : P₀) : E) + ((H u₁ - (u₁ : E)) - (H u₂ - (u₂ : E))) := by
      simp only [Submodule.coe_sub]; abel
    rw [heq]
    calc ‖((u₁ - u₂ : P₀) : E) + ((H u₁ - (u₁ : E)) - (H u₂ - (u₂ : E)))‖
        ≤ ‖((u₁ - u₂ : P₀) : E)‖ + ‖(H u₁ - (u₁ : E)) - (H u₂ - (u₂ : E))‖ := norm_add_le _ _
      _ = ‖u₁ - u₂‖ + ‖(H u₁ - (u₁ : E)) - (H u₂ - (u₂ : E))‖ := rfl
      _ ≤ ‖u₁ - u₂‖ + (1 / 16 : ℝ) * ‖u₁ - u₂‖ := add_le_add_right hdiff _
      _ ≤ (9 / 8 : ℝ) * ‖u₁ - u₂‖ := by linarith [norm_nonneg (u₁ - u₂)]
  -- Step 6: Prove `fderiv ℝ (D.atlas.immersion ∘ r_ret) x₀ = T₀.val`.
  let F_ret : E → E := D.atlas.immersion ∘ r_ret
  have hF_ret_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F_ret t_ret :=
    D.atlas.contMDiff_immersion.comp_contMDiffOn hr_ret_sm
  have hF_ret_cd : ContDiffOn ℝ ∞ F_ret t_ret := contMDiffOn_iff_contDiffOn.mp hF_ret_sm
  have hF_ret_diff_at : ∀ z ∈ t_ret, DifferentiableAt ℝ F_ret z := fun z hz ↦
    (hF_ret_cd.contDiffAt (ht_ret_open.mem_nhds hz)).differentiableAt (by simp)
  have hnorm_y₀_eq : TauCeti.normalSubspace IP D.atlas.immersion y₀ = P₀ᗮ := by
    have hch_src : y₀ ∈ (extChartAt IP y₀).source := mem_extChartAt_source y₀
    -- Compare tangent spaces using `sheetChart i₀`.
    have hy₀_sh : y₀ ∈ (D.atlas.sheetChart i₀).source := by
      rw [D.atlas.sheetChart_source]; exact ⟨a₀, ha₀_eq⟩
    have ha₀_tgt : a₀.val ∈ (D.atlas.sheetChart i₀).target := by
      rw [D.atlas.sheetChart_target]; exact a₀.property
    have hsh_eq : D.atlas.sheetChart i₀ y₀ = a₀.val := by
      rw [← ha₀_eq, D.atlas.sheetChart_apply]
    have hmf_imm := D.atlas.contMDiff_immersion.mdifferentiableAt (x := y₀) (by simp)
    have hsymm_sm : ContMDiffOn IP IP ∞ (D.atlas.sheetChart i₀).symm (D.atlas.sheetChart i₀).target := by
      have hmem : D.atlas.sheetChart i₀ ∈ IsManifold.maximalAtlas IP ∞ D.atlas.manifold :=
        IsManifold.subset_maximalAtlas (mem_iUnion₂.mpr ⟨i₀, inferInstance, mem_singleton _⟩)
      exact contMDiffOn_symm_of_mem_maximalAtlas hmem
    have hmf_symm := (hsymm_sm.contMDiffAt ((D.atlas.sheetChart i₀).open_target.mem_nhds ha₀_tgt)).mdifferentiableAt (by simp)
    have hcomp_eq : D.atlas.immersion ∘ (D.atlas.sheetChart i₀).symm =ᶠ[𝓝 a₀.val] G₀ := by
      filter_upwards [hV₀_open.mem_nhds a₀.property] with a ha
      change D.atlas.immersion ((D.atlas.sheetChart i₀).symm a) = G₀ a
      rw [D.atlas.sheetChart_symm_apply i₀ a ha, D.atlas.immersion_comp_ιMap]
    have hcomp_fd : mfderiv IP 𝓘(ℝ, E) (D.atlas.immersion ∘ (D.atlas.sheetChart i₀).symm) a₀.val =
        fderiv ℝ G₀ a₀.val := by
      rw [mfderiv_eq_fderiv, hcomp_eq.fderiv_eq]; ext; rfl
    have hsymm_val : (D.atlas.sheetChart i₀).symm a₀.val = y₀ := by
      rw [D.atlas.sheetChart_symm_apply i₀ a₀.val a₀.property, ha₀_eq]
    have hchain := mfderiv_comp a₀.val (by rwa [hsymm_val]) hmf_symm
    rw [hcomp_fd, hsymm_val] at hchain
    have hsh_sm : ContMDiffOn IP IP ∞ (D.atlas.sheetChart i₀) (D.atlas.sheetChart i₀).source := by
      have hmem : D.atlas.sheetChart i₀ ∈ IsManifold.maximalAtlas IP ∞ D.atlas.manifold :=
        IsManifold.subset_maximalAtlas (mem_iUnion₂.mpr ⟨i₀, inferInstance, mem_singleton _⟩)
      exact contMDiffOn_of_mem_maximalAtlas hmem
    have hmf_sh := (hsh_sm.contMDiffAt ((D.atlas.sheetChart i₀).open_source.mem_nhds hy₀_sh)).mdifferentiableAt (by simp)
    have hinv_id : (D.atlas.sheetChart i₀) ∘ (D.atlas.sheetChart i₀).symm =ᶠ[𝓝 a₀.val] id := by
      filter_upwards [(D.atlas.sheetChart i₀).open_target.mem_nhds ha₀_tgt] with a ha
      exact (D.atlas.sheetChart i₀).right_inv ha
    have hright_inv := mfderiv_comp a₀.val (by rwa [hsymm_val]) hmf_symm
    rw [show mfderiv IP IP ((D.atlas.sheetChart i₀) ∘ (D.atlas.sheetChart i₀).symm) a₀.val =
      ContinuousLinearMap.id ℝ Plane by
      rw [mfderiv_eq_fderiv, hinv_id.fderiv_eq, fderiv_id]; ext; rfl, hsymm_val] at hright_inv
    have hsurj : Surjective (mfderiv IP IP (D.atlas.sheetChart i₀).symm a₀.val) := by
      have hinv2 := mfderiv_comp y₀ (by rwa [hsh_eq]) hmf_sh
      have hleft_id : (D.atlas.sheetChart i₀).symm ∘ (D.atlas.sheetChart i₀) =ᶠ[𝓝 y₀] id := by
        filter_upwards [(D.atlas.sheetChart i₀).open_source.mem_nhds hy₀_sh] with y hy
        exact (D.atlas.sheetChart i₀).left_inv hy
      rw [hsh_eq, hleft_id.mfderiv_eq, mfderiv_id] at hinv2
      intro v
      exact ⟨mfderiv IP IP (D.atlas.sheetChart i₀) y₀ v, DFunLike.congr_fun hinv2.symm v⟩
    have hrange_eq : (mfderiv IP 𝓘(ℝ, E) D.atlas.immersion y₀ : Plane →L[ℝ] E).range = P₀ := by
      ext w
      constructor
      · rintro ⟨v, hv⟩
        obtain ⟨u, rfl⟩ := hsurj v
        refine ⟨u, ?_⟩
        exact (DFunLike.congr_fun hchain u).trans hv
      · rintro ⟨u, hu⟩
        refine ⟨mfderiv IP IP (D.atlas.sheetChart i₀).symm a₀.val u, ?_⟩
        exact (DFunLike.congr_fun hchain.symm u).trans hu
    exact congrArg Submodule.orthogonal hrange_eq
  have hF_ret_tan : ∀ v : P₀, fderiv ℝ F_ret x₀ (v : E) = (v : E) := by
    intro v
    let γ : ℝ → E := fun s ↦ H (π₀ x₀ + s • v)
    have hline : HasDerivAt (fun s : ℝ ↦ π₀ x₀ + s • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (π₀ x₀)
    have hγ_deriv : HasDerivAt γ (v : E) 0 := by
      have hH0 : HasFDerivAt H P₀.subtypeL (π₀ x₀ + (0 : ℝ) • v) := by simpa using hH_fd_x₀
      exact hH0.comp_hasDerivAt 0 hline
    have hF_fix : F_ret ∘ γ =ᶠ[𝓝 (0 : ℝ)] γ := by
      have hev_ball : ∀ᶠ s : ℝ in 𝓝 0, π₀ x₀ + s • v ∈ Metric.ball (π₀ x₀) δ_H :=
        hline.continuousAt.preimage_mem_nhds (by simpa using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_H_pos))
      filter_upwards [hev_ball] with s hs
      have hu_tgt : π₀ x₀ + s • v ∈ e_ψ.target := hδ_H_sub hs
      have ha_src : e_ψ.symm (π₀ x₀ + s • v) ∈ e_ψ.source := e_ψ.map_target hu_tgt
      have ha_V₀ : e_ψ.symm (π₀ x₀ + s • v) ∈ V₀ := he_ψ_sub_V₀ ha_src
      let y_s := D.atlas.ιMap i₀ ⟨e_ψ.symm (π₀ x₀ + s • v), ha_V₀⟩
      have hy_s_ret : y_s ∈ U_ret := he_ψ_ret _ ha_src ha_V₀
      have hγs : γ s = D.atlas.immersion y_s := by
        dsimp only [γ, H, Function.comp_apply, y_s]
        rw [D.atlas.immersion_comp_ιMap]
      change D.atlas.immersion (r_ret (γ s)) = γ s
      rw [hγs, hleft_ret y_s hy_s_ret]
    have hγ0 : γ 0 = x₀ := by simp [γ, hH_x₀]
    have h1 : HasDerivAt (F_ret ∘ γ) (fderiv ℝ F_ret x₀ (v : E)) 0 := by
      have hF0 : HasFDerivAt F_ret (fderiv ℝ F_ret x₀) (γ 0) := by
        rw [hγ0]; exact (hF_ret_diff_at x₀ hx₀_t_ret).hasFDerivAt
      exact hF0.comp_hasDerivAt 0 hγ_deriv
    exact h1.unique (hγ_deriv.congr_of_eventuallyEq hF_fix)
  have hF_ret_norm : ∀ n ∈ P₀ᗮ, fderiv ℝ F_ret x₀ n = 0 := by
    intro n hn
    have hf2 : ContMDiff IP 𝓘(ℝ, E) 2 D.atlas.immersion :=
      D.atlas.contMDiff_immersion.of_le (by simp)
    have _ : IsManifold IP 2 D.atlas.manifold := IsManifold.of_le (n := ∞) (by simp)
    obtain ⟨W_t, hWt_open, hy₀_Wt, δ_t, hδ_t_pos, hinj_t, _⟩ :=
      TauCeti.exists_injOn_isOpen_image_normalTube hf2 D.atlas.injective_mfderiv_immersion y₀
    let β : ℝ → E := fun s ↦ x₀ + s • n
    have hβ_deriv : HasDerivAt β n 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add x₀
    have hc_r : ContinuousAt r_ret x₀ :=
      hr_ret_sm.continuousOn.continuousAt (ht_ret_open.mem_nhds hx₀_t_ret)
    have hF_const : F_ret ∘ β =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ x₀ := by
      have h1 : ∀ᶠ s : ℝ in 𝓝 0, β s ∈ t_ret :=
        hβ_deriv.continuousAt.preimage_mem_nhds (by simpa [β] using ht_ret_open.mem_nhds hx₀_t_ret)
      have hβ_tend : Tendsto β (𝓝 (0 : ℝ)) (𝓝 x₀) := by
        simpa [β] using hβ_deriv.continuousAt.tendsto
      have hrβ_tend : Tendsto (r_ret ∘ β) (𝓝 (0 : ℝ)) (𝓝 y₀) := by
        have h0 := hc_r.tendsto.comp hβ_tend
        rwa [hleft_ret y₀ hy₀_ret] at h0
      have h2 : ∀ᶠ s : ℝ in 𝓝 0, r_ret (β s) ∈ W_t :=
        hrβ_tend.eventually (hWt_open.mem_nhds hy₀_Wt)
      have h3 : ∀ᶠ s : ℝ in 𝓝 0, ‖β s - D.atlas.immersion (r_ret (β s))‖ < δ_t := by
        have hsub_t : Tendsto (fun s : ℝ ↦ ‖β s - D.atlas.immersion (r_ret (β s))‖) (𝓝 0) (𝓝 0) := by
          have h0 := (hβ_tend.sub (D.atlas.continuous_immersion.continuousAt.tendsto.comp hrβ_tend)).norm
          simpa only [Function.comp_apply, show D.atlas.immersion y₀ = x₀ from rfl, sub_self, norm_zero] using h0
        exact hsub_t.eventually (Iio_mem_nhds hδ_t_pos)
      have h4 : ∀ᶠ s : ℝ in 𝓝 0, ‖s • n‖ < δ_t := by
        have hcont_s : ContinuousAt (fun s : ℝ ↦ ‖s • n‖) 0 :=
          (continuousAt_id.smul continuousAt_const).norm
        exact hcont_s.eventually (Iio_mem_nhds (by simp [hδ_t_pos]))
      filter_upwards [h1, h2, h3, h4] with s hs1 hs2 hs3 hs4
      have hp₁ : (r_ret (β s), β s - D.atlas.immersion (r_ret (β s))) ∈
          {p : D.atlas.manifold × E | p.1 ∈ W_t ∧ p ∈ TauCeti.normalTube IP D.atlas.immersion δ_t} :=
        ⟨hs2, TauCeti.mem_normalTube.mpr ⟨(hnorm_ret (β s) hs1).2, hs3⟩⟩
      have hp₂ : (y₀, s • n) ∈
          {p : D.atlas.manifold × E | p.1 ∈ W_t ∧ p ∈ TauCeti.normalTube IP D.atlas.immersion δ_t} :=
        ⟨hy₀_Wt, TauCeti.mem_normalTube.mpr ⟨hnorm_y₀_eq.symm ▸ P₀ᗮ.smul_mem s hn, hs4⟩⟩
      have hsum : D.atlas.immersion (r_ret (β s)) + (β s - D.atlas.immersion (r_ret (β s))) =
          D.atlas.immersion y₀ + s • n := by
        rw [add_sub_cancel]
      have hry : r_ret (β s) = y₀ := congrArg Prod.fst (hinj_t hp₁ hp₂ hsum)
      change D.atlas.immersion (r_ret (β s)) = x₀
      rw [hry]
    have h1 : HasDerivAt (F_ret ∘ β) (fderiv ℝ F_ret x₀ n) 0 := by
      have hF0 : HasFDerivAt F_ret (fderiv ℝ F_ret x₀) (β 0) := by
        simp only [β, zero_smul, add_zero]
        exact (hF_ret_diff_at x₀ hx₀_t_ret).hasFDerivAt
      exact hF0.comp_hasDerivAt 0 hβ_deriv
    exact h1.unique ((hasDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq hF_const)
  have hF_ret_fderiv_x₀ : fderiv ℝ F_ret x₀ = T₀.val := by
    ext w
    have hdecomp : w = (π₀ w : E) + (w - (π₀ w : E)) := by abel
    have hperp : w - (π₀ w : E) ∈ P₀ᗮ := by
      change w - P₀.starProjection w ∈ P₀ᗮ
      exact Submodule.sub_starProjection_mem_orthogonal w
    conv_lhs => rw [hdecomp]
    rw [map_add, hF_ret_tan (π₀ w), hF_ret_norm _ hperp, add_zero]
    rfl
  -- Step 7: Normal-fiber tilt helper on `e_ψ.symm '' ball (π₀ x₀) δ_H`.
  have hnorm_tilt_on_H : ∀ (u : P₀) (hu : u ∈ Metric.ball (π₀ x₀) δ_H)
      (n : E), n ∈ TauCeti.normalSubspace IP D.atlas.immersion
        (D.atlas.ιMap i₀ ⟨e_ψ.symm u, he_ψ_sub_V₀ (e_ψ.map_target (hδ_H_sub hu))⟩) →
      ‖π₀ n‖ ≤ (1 / 16 : ℝ) * ‖n‖ := by
    intro u hu n hn
    have hu_tgt : u ∈ e_ψ.target := hδ_H_sub hu
    have ha_src : e_ψ.symm u ∈ e_ψ.source := e_ψ.map_target hu_tgt
    have ha_V₀ : e_ψ.symm u ∈ V₀ := he_ψ_sub_V₀ ha_src
    let y_u := D.atlas.ιMap i₀ ⟨e_ψ.symm u, ha_V₀⟩
    have hH_fd_u : HasFDerivAt H (fderiv ℝ H u) u :=
      ((hH_sm.contDiffAt (e_ψ.open_target.mem_nhds hu_tgt)).differentiableAt (by simp)).hasFDerivAt
    -- Differentiate `H = immersion ∘ (sheetChart i₀).symm ∘ e_ψ.symm` at `u`.
    have hrange_in : ∀ w : P₀, fderiv ℝ H u w ∈
        (mfderiv IP 𝓘(ℝ, E) D.atlas.immersion y_u : Plane →L[ℝ] E).range := by
      intro w
      let φ_u : P₀ → D.atlas.manifold := (D.atlas.sheetChart i₀).symm ∘ e_ψ.symm
      have hφ_u_eq : D.atlas.immersion ∘ φ_u =ᶠ[𝓝 u] H := by
        filter_upwards [e_ψ.open_target.mem_nhds hu_tgt] with v hv
        change D.atlas.immersion ((D.atlas.sheetChart i₀).symm (e_ψ.symm v)) = G₀ (e_ψ.symm v)
        rw [D.atlas.sheetChart_symm_apply i₀ _ (he_ψ_sub_V₀ (e_ψ.map_target hv)),
          D.atlas.immersion_comp_ιMap]
      have hφ_u_val : φ_u u = y_u := by
        change (D.atlas.sheetChart i₀).symm (e_ψ.symm u) = y_u
        exact D.atlas.sheetChart_symm_apply i₀ (e_ψ.symm u) ha_V₀
      have hsh_symm_sm : ContMDiffOn IP IP ∞ (D.atlas.sheetChart i₀).symm (D.atlas.sheetChart i₀).target :=
        contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (mem_iUnion₂.mpr ⟨i₀, inferInstance, mem_singleton _⟩))
      have ha_tgt : e_ψ.symm u ∈ (D.atlas.sheetChart i₀).target := by
        rw [D.atlas.sheetChart_target]; exact ha_V₀
      have hφ_u_md : MDifferentiableAt 𝓘(ℝ, P₀) IP φ_u u :=
        ((hsh_symm_sm.contMDiffAt ((D.atlas.sheetChart i₀).open_target.mem_nhds ha_tgt)).mdifferentiableAt (by simp)).comp u
          ((he_ψ_symm_sm.contDiffAt (e_ψ.open_target.mem_nhds hu_tgt)).differentiableAt (by simp)).mdifferentiableAt
      have himm_md : MDifferentiableAt IP 𝓘(ℝ, E) D.atlas.immersion (φ_u u) :=
        D.atlas.contMDiff_immersion.mdifferentiableAt (by simp)
      have hchain := mfderiv_comp u himm_md hφ_u_md
      have heq_fd : mfderiv 𝓘(ℝ, P₀) 𝓘(ℝ, E) (D.atlas.immersion ∘ φ_u) u = fderiv ℝ H u := by
        rw [mfderiv_eq_fderiv, hφ_u_eq.fderiv_eq]; ext; rfl
      rw [heq_fd, hφ_u_val] at hchain
      refine ⟨mfderiv 𝓘(ℝ, P₀) IP φ_u u w, ?_⟩
      exact (DFunLike.congr_fun hchain w).symm
    let v : P₀ := π₀ n
    have horth : ⟪n, fderiv ℝ H u v⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (hrange_in v) hn
    have hself : ⟪n, (v : E)⟫_ℝ = ‖v‖ ^ 2 := by
      have hdecomp : n = (v : E) + (n - (v : E)) := by abel
      have hperp : n - (v : E) ∈ P₀ᗮ := by
        change n - P₀.starProjection n ∈ P₀ᗮ
        exact Submodule.sub_starProjection_mem_orthogonal n
      conv_lhs => rw [hdecomp]
      rw [inner_add_left, real_inner_self_eq_norm_sq,
        Submodule.inner_left_of_mem_orthogonal v.property hperp, add_zero]; rfl
    have hsq : ‖v‖ ^ 2 ≤ (1 / 16 : ℝ) * ‖n‖ * ‖v‖ := by
      calc ‖v‖ ^ 2
          = ⟪n, (v : E)⟫_ℝ := hself.symm
        _ = ⟪n, (v : E) - fderiv ℝ H u v⟫_ℝ := by rw [inner_sub_right, horth, sub_zero]
        _ ≤ ‖n‖ * ‖(v : E) - fderiv ℝ H u v‖ := real_inner_le_norm _ _
        _ = ‖n‖ * ‖(fderiv ℝ H u - P₀.subtypeL) v‖ := by
              rw [norm_sub_rev]; rfl
        _ ≤ ‖n‖ * (‖fderiv ℝ H u - P₀.subtypeL‖ * ‖v‖) := by
              gcongr; exact (fderiv ℝ H u - P₀.subtypeL).le_opNorm v
        _ ≤ ‖n‖ * ((1 / 16 : ℝ) * ‖v‖) := by
              gcongr; exact hδ_H_bd hu
        _ = (1 / 16 : ℝ) * ‖n‖ * ‖v‖ := by ring
    by_cases hv : ‖v‖ = 0
    · rw [hv]; positivity
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      nlinarith
  -- Step 8: Pick `ρ₀ > 0` small enough for all conditions simultaneously.
  let W_src : Set D.atlas.manifold :=
    (D.atlas.sheetChart i₀).source ∩ D.atlas.sheetChart i₀ ⁻¹' (e_ψ.source ∩ e_ψ ⁻¹' Metric.ball (π₀ x₀) δ_H)
  have hW_src_open : IsOpen W_src := by
    have h1 : IsOpen (e_ψ.source ∩ e_ψ ⁻¹' Metric.ball (π₀ x₀) δ_H) :=
      e_ψ.continuousOn.isOpen_inter_preimage e_ψ.open_source Metric.isOpen_ball
    exact (D.atlas.sheetChart i₀).continuousOn.isOpen_inter_preimage
      (D.atlas.sheetChart i₀).open_source h1
  have hy₀_W_src : y₀ ∈ W_src := by
    have hy₀_sh : y₀ ∈ (D.atlas.sheetChart i₀).source := by
      rw [D.atlas.sheetChart_source]; exact ⟨a₀, ha₀_eq⟩
    have hval : D.atlas.sheetChart i₀ y₀ = a₀.val := by
      rw [← ha₀_eq, D.atlas.sheetChart_apply]
    have ha_src : a₀.val ∈ e_ψ.source := he_ψ_src.symm ▸ ha₀_S₀
    refine ⟨hy₀_sh, ?_⟩
    rw [mem_preimage, hval]
    exact ⟨ha_src, by rw [mem_preimage, he_ψ_apply a₀.val ha_src]; simp [ψ₀, hx₀_eq, hδ_H_pos]⟩
  have hF_fd_cont : ContinuousAt (fderiv ℝ F_ret) x₀ :=
    (hF_ret_cd.continuousOn_fderiv_of_isOpen ht_ret_open (by simp)).continuousAt
      (ht_ret_open.mem_nhds hx₀_t_ret)
  have hF_fd_ev : ∀ᶠ z in 𝓝 x₀, ‖fderiv ℝ F_ret z - T₀.val‖ < 1 / 32 := by
    let bE := stdOrthonormalBasis ℝ E
    let dE := Module.finrank ℝ E
    let δE : ℝ := 1 / (32 * ((dE : ℝ) + 1))
    have hδE_pos : 0 < δE := by dsimp [δE]; positivity
    have hbi : ∀ i : Fin dE, ∀ᶠ z in 𝓝 x₀, ‖fderiv ℝ F_ret z (bE i) - T₀.val (bE i)‖ < δE := by
      intro i
      have hc : ContinuousAt (fun z : E ↦ fderiv ℝ F_ret z (bE i)) x₀ :=
        hF_fd_cont.clm_apply continuousAt_const
      have h0 : fderiv ℝ F_ret x₀ (bE i) = T₀.val (bE i) := by rw [hF_ret_fderiv_x₀]
      filter_upwards [Metric.tendsto_nhds.mp (h0 ▸ hc.tendsto) δE hδE_pos] with z hz
      rwa [dist_eq_norm] at hz
    have hall : ∀ᶠ z in 𝓝 x₀, ∀ i : Fin dE, ‖fderiv ℝ F_ret z (bE i) - T₀.val (bE i)‖ < δE :=
      Filter.eventually_all.mpr hbi
    filter_upwards [hall] with z hz
    let S_z : ℝ := ∑ i : Fin dE, ‖fderiv ℝ F_ret z (bE i) - T₀.val (bE i)‖
    have hS_lt : S_z < 1 / 32 := by
      calc S_z
          ≤ ∑ _i : Fin dE, δE := Finset.sum_le_sum fun i _ ↦ (hz i).le
        _ = (dE : ℝ) * δE := by simp
        _ < ((dE : ℝ) + 1) * δE := by gcongr; linarith
        _ = 1 / 32 := by dsimp [δE]; field_simp
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) fun v ↦ ?_) hS_lt
    have hv : v = ∑ i : Fin dE, ⟪bE i, v⟫_ℝ • bE i := (bE.sum_repr' v).symm
    conv_lhs => rw [hv]
    rw [map_sum]
    calc ‖∑ i : Fin dE, (fderiv ℝ F_ret z - T₀.val) (⟪bE i, v⟫_ℝ • bE i)‖
        ≤ ∑ i : Fin dE, ‖(fderiv ℝ F_ret z - T₀.val) (⟪bE i, v⟫_ℝ • bE i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin dE, |⟪bE i, v⟫_ℝ| * ‖fderiv ℝ F_ret z (bE i) - T₀.val (bE i)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin dE, ‖v‖ * ‖fderiv ℝ F_ret z (bE i) - T₀.val (bE i)‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            gcongr
            simpa [bE.orthonormal.norm_eq_one i] using abs_real_inner_le_norm (bE i) v
      _ = S_z * ‖v‖ := by rw [← Finset.mul_sum]; ring
  have hc_r_x₀ : ContinuousAt r_ret x₀ :=
    hr_ret_sm.continuousOn.continuousAt (ht_ret_open.mem_nhds hx₀_t_ret)
  have hr_W_src_ev : ∀ᶠ z in 𝓝 x₀, r_ret z ∈ W_src :=
    hc_r_x₀.preimage_mem_nhds (by rw [hleft_ret y₀ hy₀_ret]; exact hW_src_open.mem_nhds hy₀_W_src)
  have hp₀_src_ev : ∀ᶠ z in 𝓝 x₀, p₀ z ∈ e_ψ.source :=
    p₀.continuous.continuousAt.preimage_mem_nhds
      (by rw [hp₀_x₀]; exact e_ψ.open_source.mem_nhds (he_ψ_src.symm ▸ ha₀_S₀))
  let _ : ∀ k : ℕ, IsFiniteMeasureOnCompacts (S (D.diag k)).curvatureEnergyMeasure :=
    fun k ↦ (S (D.diag k)).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  obtain ⟨r_Λ, hr_Λ_pos, b_Λ, hb_Λ_lt, hΛ_cb, _⟩ :=
    exists_closedBall_joint_slack_of_singleton_lt hΛ_vague x₀ hSmall
  have hAll_ev : ∀ᶠ z in 𝓝 x₀,
      z ∈ t_ret ∩ D.atlas.U i₀ ∧ z ∈ O_tilt ∧
      ‖fderiv ℝ F_ret z - T₀.val‖ < 1 / 32 ∧
      r_ret z ∈ W_src ∧ p₀ z ∈ e_ψ.source :=
    Filter.inter_mem ((ht_ret_open.inter (D.atlas.isOpen_U i₀)).mem_nhds ⟨hx₀_t_ret, hx₀_mem.2⟩) <|
      Filter.inter_mem (hO_tilt_open.mem_nhds hx₀_Otilt) <|
        Filter.inter_mem hF_fd_ev (Filter.inter_mem hr_W_src_ev hp₀_src_ev)
  obtain ⟨r_nbhd, hr_nbhd_pos, hr_nbhd⟩ := Metric.mem_nhds_iff.mp hAll_ev
  let ρ₀ : ℝ := min (min (r_nbhd / 4) (δ_H / 4)) (r_Λ / 4)
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have h4ρ₀_le_nbhd : 4 * ρ₀ ≤ r_nbhd := by
    have : ρ₀ ≤ r_nbhd / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h4ρ₀_le_δH : 4 * ρ₀ ≤ δ_H := by
    have : ρ₀ ≤ δ_H / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have h4ρ₀_le_Λ : 4 * ρ₀ ≤ r_Λ := by
    have : ρ₀ ≤ r_Λ / 4 := min_le_right _ _; linarith
  have hball_prop : ∀ z ∈ Metric.ball x₀ (4 * ρ₀),
      z ∈ t_ret ∩ D.atlas.U i₀ ∧ z ∈ O_tilt ∧
      ‖fderiv ℝ F_ret z - T₀.val‖ < 1 / 32 ∧
      r_ret z ∈ W_src ∧ p₀ z ∈ e_ψ.source :=
    fun z hz ↦ hr_nbhd (Metric.ball_subset_ball h4ρ₀_le_nbhd hz)
  have hΛ_4ρ₀ : Λ (Metric.closedBall x₀ (4 * ρ₀)) < ENNReal.ofReal (1 / 4) :=
    ((measure_mono (Metric.closedBall_subset_closedBall h4ρ₀_le_Λ)).trans_lt hΛ_cb).trans hb_Λ_lt
  -- Step 9: Define `e_φ₀` with target `Metric.ball (π₀ x₀) (7 / 2 * ρ₀)` and `W_y₀`.
  let U_φ_plane : Set Plane := e_ψ.source ∩ e_ψ ⁻¹' Metric.ball (π₀ x₀) ((7 / 2 : ℝ) * ρ₀)
  have hU_φ_open : IsOpen U_φ_plane :=
    e_ψ.continuousOn.isOpen_inter_preimage e_ψ.open_source Metric.isOpen_ball
  let e_ψ_r : OpenPartialHomeomorph Plane P₀ := e_ψ.restr U_φ_plane
  have he_ψ_r_src : e_ψ_r.source = U_φ_plane := by
    ext a; simp only [e_ψ_r, OpenPartialHomeomorph.restr_source, hU_φ_open.interior_eq, mem_inter_iff]
    exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨ha.1, ha⟩⟩
  have he_ψ_r_tgt : e_ψ_r.target = Metric.ball (π₀ x₀) ((7 / 2 : ℝ) * ρ₀) := by
    ext u
    constructor
    · intro hu
      have ha_src : e_ψ_r.symm u ∈ e_ψ_r.source := e_ψ_r.map_target hu
      rw [he_ψ_r_src] at ha_src
      have h1 := e_ψ_r.right_inv hu
      change e_ψ (e_ψ_r.symm u) = u at h1
      rw [← h1]
      exact ha_src.2
    · intro hu
      have hu_δ : u ∈ Metric.ball (π₀ x₀) δ_H :=
        Metric.ball_subset_ball (by linarith) hu
      have hu_tgt : u ∈ e_ψ.target := hδ_H_sub hu_δ
      have ha_in : e_ψ.symm u ∈ U_φ_plane :=
        ⟨e_ψ.map_target hu_tgt, by simpa [mem_preimage, e_ψ.right_inv hu_tgt] using hu⟩
      have hmem : e_ψ.symm u ∈ e_ψ_r.source := he_ψ_r_src.symm ▸ ha_in
      have := e_ψ_r.map_source hmem
      change e_ψ (e_ψ.symm u) ∈ e_ψ_r.target at this
      rwa [e_ψ.right_inv hu_tgt] at this
  let e_φ₀ : OpenPartialHomeomorph D.atlas.manifold P₀ :=
    (D.atlas.sheetChart i₀).trans e_ψ_r
  have he_φ₀_src : e_φ₀.source =
      (D.atlas.sheetChart i₀).source ∩ D.atlas.sheetChart i₀ ⁻¹' U_φ_plane := by
    simp [e_φ₀, he_ψ_r_src]
  have he_φ₀_tgt : e_φ₀.target = Metric.ball (π₀ x₀) ((7 / 2 : ℝ) * ρ₀) := by
    ext u
    simp only [e_φ₀, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
      he_ψ_r_tgt, and_iff_left_iff_imp]
    intro hu
    have ha_src : e_ψ_r.symm u ∈ e_ψ.source := by
      have := e_ψ_r.map_target (he_ψ_r_tgt.symm ▸ hu)
      rw [he_ψ_r_src] at this
      exact this.1
    rw [D.atlas.sheetChart_target]
    exact he_ψ_sub_V₀ ha_src
  have hy₀_φ₀ : y₀ ∈ e_φ₀.source := by
    rw [he_φ₀_src]
    have hy₀_sh : y₀ ∈ (D.atlas.sheetChart i₀).source := by
      rw [D.atlas.sheetChart_source]; exact ⟨a₀, ha₀_eq⟩
    have hval : D.atlas.sheetChart i₀ y₀ = a₀.val := by
      rw [← ha₀_eq, D.atlas.sheetChart_apply]
    have ha_src : a₀.val ∈ e_ψ.source := he_ψ_src.symm ▸ ha₀_S₀
    refine ⟨hy₀_sh, ?_⟩
    rw [mem_preimage, hval]
    exact ⟨ha_src, by rw [mem_preimage, he_ψ_apply a₀.val ha_src]; simp [ψ₀, hx₀_eq, hρ₀_pos]⟩
  have he_φ₀_eqOn : EqOn e_φ₀ (π₀ ∘ D.atlas.immersion) e_φ₀.source := by
    intro y hy
    rw [he_φ₀_src] at hy
    rw [D.atlas.sheetChart_source] at hy
    obtain ⟨a, ha_eq⟩ := hy.1
    have hval : D.atlas.sheetChart i₀ y = a.val := by
      rw [← ha_eq, D.atlas.sheetChart_apply]
    have ha_src : a.val ∈ e_ψ.source := by
      have := hy.2
      rw [mem_preimage, hval] at this
      exact this.1
    change e_ψ (D.atlas.sheetChart i₀ y) = π₀ (D.atlas.immersion y)
    rw [hval, he_ψ_apply a.val ha_src, ← ha_eq, D.atlas.immersion_comp_ιMap]
    rfl
  have he_φ₀_symm_eq : ∀ u ∈ e_φ₀.target,
      D.atlas.immersion (e_φ₀.symm u) = H u := by
    intro u hu
    have hu_ball : u ∈ Metric.ball (π₀ x₀) ((7 / 2 : ℝ) * ρ₀) := by rwa [← he_φ₀_tgt]
    have hu_δ : u ∈ Metric.ball (π₀ x₀) δ_H :=
      Metric.ball_subset_ball (by linarith) hu_ball
    have hu_tgt : u ∈ e_ψ.target := hδ_H_sub hu_δ
    have hsymm_r : e_ψ_r.symm u = e_ψ.symm u := by
      have ha_in : e_ψ.symm u ∈ e_ψ_r.source :=
        he_ψ_r_src.symm ▸ ⟨e_ψ.map_target hu_tgt, by simpa [mem_preimage, e_ψ.right_inv hu_tgt] using hu_ball⟩
      have h1 : e_ψ_r (e_ψ.symm u) = u := by
        change e_ψ (e_ψ.symm u) = u; exact e_ψ.right_inv hu_tgt
      have h2 := e_ψ_r.left_inv ha_in
      rwa [h1] at h2
    have ha_V₀ : e_ψ.symm u ∈ V₀ := he_ψ_sub_V₀ (e_ψ.map_target hu_tgt)
    change D.atlas.immersion ((D.atlas.sheetChart i₀).symm (e_ψ_r.symm u)) = G₀ (e_ψ.symm u)
    rw [hsymm_r, D.atlas.sheetChart_symm_apply i₀ _ ha_V₀, D.atlas.immersion_comp_ιMap]
  have he_φ₀_src_sub : e_φ₀.source ⊆
      U_ret ∩ range (D.atlas.ιMap i₀) ∩ D.atlas.immersion ⁻¹' Metric.ball x₀ (4 * ρ₀) := by
    intro y hy
    have hy' := hy
    rw [he_φ₀_src, D.atlas.sheetChart_source] at hy'
    obtain ⟨a, ha_eq⟩ := hy'.1
    have hval : D.atlas.sheetChart i₀ y = a.val := by
      rw [← ha_eq, D.atlas.sheetChart_apply]
    have ha_U : a.val ∈ U_φ_plane := by simpa [mem_preimage, hval] using hy'.2
    have hy_ret : y ∈ U_ret := by rw [← ha_eq]; exact he_ψ_ret a.val ha_U.1 a.property
    have hu_in : e_φ₀ y ∈ Metric.ball (π₀ x₀) ((7 / 2 : ℝ) * ρ₀) := by
      rw [← he_φ₀_tgt]; exact e_φ₀.map_source hy
    have hu_δ : e_φ₀ y ∈ Metric.ball (π₀ x₀) δ_H :=
      Metric.ball_subset_ball (by linarith) hu_in
    have hx₀_δ : π₀ x₀ ∈ Metric.ball (π₀ x₀) δ_H := Metric.mem_ball_self hδ_H_pos
    have himm_eq : D.atlas.immersion y = H (e_φ₀ y) := by
      conv_lhs => rw [← e_φ₀.left_inv hy]
      exact he_φ₀_symm_eq (e_φ₀ y) (e_φ₀.map_source hy)
    have hdist_lt : dist (D.atlas.immersion y) x₀ < 4 * ρ₀ := by
      rw [himm_eq, ← hH_x₀, dist_eq_norm]
      have h1 := hH_lip (e_φ₀ y) hu_δ (π₀ x₀) hx₀_δ
      have h2 : ‖e_φ₀ y - π₀ x₀‖ < (7 / 2 : ℝ) * ρ₀ := by simpa [dist_eq_norm] using hu_in
      linarith
    exact ⟨⟨hy_ret, ⟨a, ha_eq⟩⟩, hdist_lt⟩
  have he_φ₀_sm : ContMDiffOn IP 𝓘(ℝ, P₀) ∞ e_φ₀ e_φ₀.source := by
    have hsh_sm : ContMDiffOn IP IP ∞ (D.atlas.sheetChart i₀) (D.atlas.sheetChart i₀).source :=
      contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (mem_iUnion₂.mpr ⟨i₀, inferInstance, mem_singleton _⟩))
    have hψ_cd : ContDiffOn ℝ ∞ e_ψ_r e_ψ_r.source := by
      refine (hψ₀_sm.mono (by rw [he_ψ_r_src]; exact inter_subset_left.trans he_ψ_sub_V₀)).congr ?_
      intro a ha
      exact he_ψ_apply a (he_ψ_r_src ▸ ha).1
    exact (contMDiffOn_iff_contDiffOn.mpr hψ_cd).comp
      (hsh_sm.mono (by rw [he_φ₀_src]; exact inter_subset_left))
      (fun y hy ↦ by rw [he_φ₀_src] at hy; change D.atlas.sheetChart i₀ y ∈ e_ψ_r.source; rw [he_ψ_r_src]; exact hy.2)
  have he_φ₀_symm_sm : ContMDiffOn 𝓘(ℝ, P₀) IP ∞ e_φ₀.symm e_φ₀.target := by
    have hsh_symm_sm : ContMDiffOn IP IP ∞ (D.atlas.sheetChart i₀).symm (D.atlas.sheetChart i₀).target :=
      contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (mem_iUnion₂.mpr ⟨i₀, inferInstance, mem_singleton _⟩))
    have hψ_symm_cd : ContDiffOn ℝ ∞ e_ψ_r.symm e_φ₀.target := by
      refine (he_ψ_symm_sm.mono (by
        intro u hu
        exact hδ_H_sub (Metric.ball_subset_ball (by linarith) (he_φ₀_tgt ▸ hu)))).congr ?_
      intro u hu
      have hu_ball : u ∈ Metric.ball (π₀ x₀) ((7 / 2 : ℝ) * ρ₀) := by rwa [← he_φ₀_tgt]
      have hu_δ : u ∈ Metric.ball (π₀ x₀) δ_H :=
        Metric.ball_subset_ball (by linarith) hu_ball
      have hu_tgt : u ∈ e_ψ.target := hδ_H_sub hu_δ
      have ha_in : e_ψ.symm u ∈ e_ψ_r.source :=
        he_ψ_r_src.symm ▸ ⟨e_ψ.map_target hu_tgt, by simpa [mem_preimage, e_ψ.right_inv hu_tgt] using hu_ball⟩
      have h1 : e_ψ_r (e_ψ.symm u) = u := by
        change e_ψ (e_ψ.symm u) = u; exact e_ψ.right_inv hu_tgt
      have h2 := e_ψ_r.left_inv ha_in
      rwa [h1] at h2
    exact hsh_symm_sm.comp (contMDiffOn_iff_contDiffOn.mpr hψ_symm_cd)
      (fun u hu ↦ by
        have hu_r : u ∈ e_ψ_r.target := he_ψ_r_tgt.symm ▸ (by rwa [← he_φ₀_tgt])
        have ha_src : e_ψ_r.symm u ∈ U_φ_plane := he_ψ_r_src ▸ e_ψ_r.map_target hu_r
        change e_ψ_r.symm u ∈ (D.atlas.sheetChart i₀).target
        rw [D.atlas.sheetChart_target]
        exact he_ψ_sub_V₀ ha_src.1)
  -- Define `W_y₀`
  let W_y₀ : Set D.atlas.manifold :=
    e_φ₀.source ∩ D.atlas.immersion ⁻¹' Metric.ball x₀ (ρ₀ / 4)
  have hW_y₀_open : IsOpen W_y₀ :=
    e_φ₀.open_source.inter (Metric.isOpen_ball.preimage D.atlas.continuous_immersion)
  have hy₀_W_y₀ : y₀ ∈ W_y₀ := ⟨hy₀_φ₀, Metric.mem_ball_self (by positivity)⟩
  -- Helper: every `z ∈ D.atlas.D i₀ ∩ ball x₀ (4 * ρ₀)` lies in `H '' ball (π₀ x₀) δ_H` and `immersion '' U_ret`.
  have hD_in_H : ∀ z ∈ D.atlas.D i₀ ∩ Metric.ball x₀ (4 * ρ₀),
      π₀ z ∈ Metric.ball (π₀ x₀) δ_H ∧ H (π₀ z) = z ∧ z ∈ D.atlas.immersion '' U_ret := by
    rintro z ⟨hzD, hzB⟩
    have hzp := hball_prop z hzB
    have hzU : z ∈ D.atlas.U i₀ := hzp.1.2
    have hpa_src : p₀ z ∈ e_ψ.source := hzp.2.2.2.2
    have hpa_V₀ : p₀ z ∈ V₀ := he_ψ_sub_V₀ hpa_src
    have hGz : G₀ (p₀ z) = z := (hchart₀.regular.1 z ⟨hzD, hzU⟩).2
    have hπz_eq : e_ψ (p₀ z) = π₀ z := by rw [he_ψ_apply _ hpa_src]; simp [ψ₀, hGz]
    have hsymm_z : e_ψ.symm (π₀ z) = p₀ z := by rw [← hπz_eq]; exact e_ψ.left_inv hpa_src
    have hπz_δ : π₀ z ∈ Metric.ball (π₀ x₀) δ_H := by
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
      calc ‖π₀ (z - x₀)‖ ≤ ‖z - x₀‖ := hπ₀_norm_le _
        _ = dist z x₀ := (dist_eq_norm z x₀).symm
        _ < 4 * ρ₀ := Metric.mem_ball.mp hzB
        _ ≤ δ_H := h4ρ₀_le_δH
    refine ⟨hπz_δ, ?_, ?_⟩
    · dsimp only [H, Function.comp_apply]; rw [hsymm_z, hGz]
    · exact ⟨D.atlas.ιMap i₀ ⟨p₀ z, hpa_V₀⟩, he_ψ_ret _ hpa_src hpa_V₀,
        by rw [D.atlas.immersion_comp_ιMap]; exact hGz⟩
  -- Projected retraction Lipschitz bound on all of `ball x₀ (4 * ρ₀)`.
  have hπF_lip : ∀ z₁ ∈ Metric.ball x₀ (4 * ρ₀), ∀ z₂ ∈ Metric.ball x₀ (4 * ρ₀),
      dist (π₀ (F_ret z₁)) (π₀ (F_ret z₂)) ≤ (33 / 32 : ℝ) * dist z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂
    have hdiff_bd := norm_sub_le_of_fderiv_sub_le_on_ball (by norm_num : (0 : ℝ) ≤ 1 / 32)
      (fun z hz ↦ hF_ret_diff_at z (hball_prop z hz).1.1)
      (fun z hz ↦ (hball_prop z hz).2.2.1.le)
      hz₁ hz₂
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hsplit : F_ret z₁ - F_ret z₂ =
        T₀.val (z₁ - z₂) + ((F_ret z₁ - T₀.val z₁) - (F_ret z₂ - T₀.val z₂)) := by
      rw [map_sub]; abel
    rw [hsplit, map_add]
    calc ‖π₀ (T₀.val (z₁ - z₂)) + π₀ ((F_ret z₁ - T₀.val z₁) - (F_ret z₂ - T₀.val z₂))‖
        ≤ ‖π₀ (T₀.val (z₁ - z₂))‖ + ‖π₀ ((F_ret z₁ - T₀.val z₁) - (F_ret z₂ - T₀.val z₂))‖ :=
            norm_add_le _ _
      _ ≤ ‖T₀.val (z₁ - z₂)‖ + ‖(F_ret z₁ - T₀.val z₁) - (F_ret z₂ - T₀.val z₂)‖ :=
            add_le_add (hπ₀_norm_le _) (hπ₀_norm_le _)
      _ ≤ ‖z₁ - z₂‖ + (1 / 32 : ℝ) * ‖z₁ - z₂‖ :=
            add_le_add (hT₀_norm_le _) hdiff_bd
      _ = (33 / 32 : ℝ) * ‖z₁ - z₂‖ := by ring
  -- `r_ret z ∈ e_φ₀.source` on all of `ball x₀ (13 / 4 * ρ₀)`.
  have hr_ret_in_φ₀ : ∀ z ∈ Metric.ball x₀ ((13 / 4 : ℝ) * ρ₀), r_ret z ∈ e_φ₀.source := by
    intro z hz
    have hz4 : z ∈ Metric.ball x₀ (4 * ρ₀) := Metric.ball_subset_ball (by linarith) hz
    have hrz_W : r_ret z ∈ W_src := (hball_prop z hz4).2.2.2.1
    rw [he_φ₀_src]
    refine ⟨hrz_W.1, ?_⟩
    have hsh_eq : e_ψ (D.atlas.sheetChart i₀ (r_ret z)) = π₀ (F_ret z) := by
      have h1 := hrz_W.1
      rw [D.atlas.sheetChart_source] at h1
      obtain ⟨a, ha_eq⟩ := h1
      have hval : D.atlas.sheetChart i₀ (r_ret z) = a.val := by
        rw [← ha_eq, D.atlas.sheetChart_apply]
      rw [hval, he_ψ_apply a.val (by simpa [mem_preimage, hval] using hrz_W.2.1)]
      change π₀ (G₀ a.val) = π₀ (D.atlas.immersion (r_ret z))
      rw [← ha_eq, D.atlas.immersion_comp_ιMap]
    refine ⟨hrz_W.2.1, ?_⟩
    rw [mem_preimage, hsh_eq, Metric.mem_ball]
    have hlip := hπF_lip z hz4 x₀ (Metric.mem_ball_self (by positivity))
    have hFx₀ : F_ret x₀ = x₀ := by change D.atlas.immersion (r_ret (D.atlas.immersion y₀)) = x₀; rw [hleft_ret y₀ hy₀_ret]
    rw [hFx₀] at hlip
    have hd : dist z x₀ < (13 / 4 : ℝ) * ρ₀ := Metric.mem_ball.mp hz
    linarith
  -- `F_ret` is `2`-Lipschitz on `ball x₀ (4 * ρ₀)`.
  have hF_ret_lip : ∀ z₁ ∈ Metric.ball x₀ (4 * ρ₀), ∀ z₂ ∈ Metric.ball x₀ (4 * ρ₀),
      dist (F_ret z₁) (F_ret z₂) ≤ 2 * dist z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂
    have hdiff_bd := norm_sub_le_of_fderiv_sub_le_on_ball (by norm_num : (0 : ℝ) ≤ 1 / 32)
      (fun z hz ↦ hF_ret_diff_at z (hball_prop z hz).1.1)
      (fun z hz ↦ (hball_prop z hz).2.2.1.le)
      hz₁ hz₂
    rw [dist_eq_norm, dist_eq_norm]
    have hsplit : F_ret z₁ - F_ret z₂ =
        T₀.val (z₁ - z₂) + ((F_ret z₁ - T₀.val z₁) - (F_ret z₂ - T₀.val z₂)) := by
      rw [map_sub]; abel
    rw [hsplit]
    calc ‖T₀.val (z₁ - z₂) + ((F_ret z₁ - T₀.val z₁) - (F_ret z₂ - T₀.val z₂))‖
        ≤ ‖T₀.val (z₁ - z₂)‖ + ‖(F_ret z₁ - T₀.val z₁) - (F_ret z₂ - T₀.val z₂)‖ := norm_add_le _ _
      _ ≤ ‖z₁ - z₂‖ + (1 / 32 : ℝ) * ‖z₁ - z₂‖ := add_le_add (hT₀_norm_le _) hdiff_bd
      _ ≤ 2 * ‖z₁ - z₂‖ := by linarith [norm_nonneg (z₁ - z₂)]
  -- Package all return values.
  refine ⟨U_ret, t_ret, r_ret, T₀, e₀, P₀, b_iso, coord, e_φ₀, ρ₀, W_y₀,
    hU_ret_open, hy₀_ret, ht_ret_open, hx₀_t_ret, himg_ret, hr_ret_sm, hleft_ret, hnorm_ret,
    he₀_ortho, he₀_span, rfl,
    fun i ↦ by
      change (bP.repr.symm (Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI i)) : E) = (bP i : E)
      rw [Complex.orthonormalBasisOneI.repr_self, ← bP.repr_self, bP.repr.symm_apply_apply],
    fun i ↦ by
      change (bP.repr.symm (EuclideanSpace.single i 1) : E) = (bP i : E)
      rw [← bP.repr_self, bP.repr.symm_apply_apply],
    hρ₀_pos, hW_y₀_open, hy₀_W_y₀,
    inter_subset_left, image_subset_iff.mpr inter_subset_right,
    fun z hz ↦ (hball_prop z hz).1,
    ?_, hF_ret_fderiv_x₀,
    fun z hz ↦ (hball_prop z hz).2.2.1.le,
    ?_,
    fun z₁ hz₁ z₂ hz₂ ↦ hπF_lip z₁ (Metric.ball_subset_ball (by linarith) hz₁)
      z₂ (Metric.ball_subset_ball (by linarith) hz₂),
    hy₀_φ₀, he_φ₀_src_sub,
    by rw [he_φ₀_tgt]; exact Metric.ball_subset_ball (by linarith),
    he_φ₀_eqOn, he_φ₀_sm, he_φ₀_symm_sm,
    ?_,
    fun z hz ↦ hr_ret_in_φ₀ z (Metric.ball_subset_ball (by linarith) hz),
    ?_⟩
  -- (b) `(1 / 8)`-Lipschitz graph property of `D.atlas.D i₀` over `P₀`.
  · intro z₁ hz₁ z₂ hz₂
    obtain ⟨hπ₁, hH₁, _⟩ := hD_in_H z₁ hz₁
    obtain ⟨hπ₂, hH₂, _⟩ := hD_in_H z₂ hz₂
    have h := hH_lip (π₀ z₁) hπ₁ (π₀ z₂) hπ₂
    rwa [hH₁, hH₂, ← map_sub] at h
  -- (c) Normal-fiber tilt on `ball x₀ (4 * ρ₀)`.
  · intro z hz n hn
    have hrz_W : r_ret z ∈ W_src := (hball_prop z hz).2.2.2.1
    have hsh_src : r_ret z ∈ (D.atlas.sheetChart i₀).source := hrz_W.1
    rw [D.atlas.sheetChart_source] at hsh_src
    obtain ⟨a, ha_eq⟩ := hsh_src
    have hval : D.atlas.sheetChart i₀ (r_ret z) = a.val := by
      rw [← ha_eq, D.atlas.sheetChart_apply]
    have ha_in : a.val ∈ e_ψ.source ∧ e_ψ a.val ∈ Metric.ball (π₀ x₀) δ_H := by
      simpa [mem_preimage, hval] using hrz_W.2
    let u := e_ψ a.val
    have hsymm_u : e_ψ.symm u = a.val := e_ψ.left_inv ha_in.1
    have hy_eq : D.atlas.ιMap i₀ ⟨e_ψ.symm u, he_ψ_sub_V₀ (e_ψ.map_target (hδ_H_sub ha_in.2))⟩ = r_ret z := by
      have h1 : (⟨e_ψ.symm u, he_ψ_sub_V₀ (e_ψ.map_target (hδ_H_sub ha_in.2))⟩ : ↥V₀) = a :=
        Subtype.ext hsymm_u
      rw [h1, ha_eq]
    exact hnorm_tilt_on_H u ha_in.2 n (hy_eq.symm ▸ hn)
  -- (d) `2`-Lipschitz bound on `immersion ∘ e_φ₀.symm` on `ball (π₀ x₀) (2 * ρ₀)`.
  · intro u₁ hu₁ u₂ hu₂
    have hu₁_tgt : u₁ ∈ e_φ₀.target := he_φ₀_tgt.symm ▸ Metric.ball_subset_ball (by linarith) hu₁
    have hu₂_tgt : u₂ ∈ e_φ₀.target := he_φ₀_tgt.symm ▸ Metric.ball_subset_ball (by linarith) hu₂
    rw [he_φ₀_symm_eq u₁ hu₁_tgt, he_φ₀_symm_eq u₂ hu₂_tgt]
    have h := hH_lip u₁ (Metric.ball_subset_ball (by linarith) hu₁)
      u₂ (Metric.ball_subset_ball (by linarith) hu₂)
    linarith [norm_nonneg (u₁ - u₂)]
  -- (e) Uniform properties for every `y_c ∈ W_y₀` and `r ∈ Ioc 0 ρ₀`.
  · intro y_c hy_c r hr x_c
    have hx_c_B : x_c ∈ Metric.ball x₀ (ρ₀ / 4) := hy_c.2
    have hcb_3r_134 : Metric.closedBall x_c (3 * r) ⊆ Metric.ball x₀ ((13 / 4 : ℝ) * ρ₀) := by
      intro w hw
      rw [Metric.mem_ball]
      have h1 := Metric.mem_closedBall.mp hw
      have h2 := Metric.mem_ball.mp hx_c_B
      have htri := dist_triangle w x_c x₀
      linarith [hr.2]
    have hcb_3r_4 : Metric.closedBall x_c (3 * r) ⊆ Metric.ball x₀ (4 * ρ₀) :=
      hcb_3r_134.trans (Metric.ball_subset_ball (by linarith))
    have hball_π_tgt : Metric.ball (π₀ x_c) r ⊆ e_φ₀.target := by
      rw [he_φ₀_tgt]
      intro u hu
      rw [Metric.mem_ball]
      have h1 := Metric.mem_ball.mp hu
      have h2 : dist (π₀ x_c) (π₀ x₀) < ρ₀ / 4 := by
        rw [dist_eq_norm, ← map_sub]
        calc ‖π₀ (x_c - x₀)‖ ≤ ‖x_c - x₀‖ := hπ₀_norm_le _
          _ = dist x_c x₀ := (dist_eq_norm x_c x₀).symm
          _ < ρ₀ / 4 := Metric.mem_ball.mp hx_c_B
      linarith [dist_triangle u (π₀ x_c) (π₀ x₀), hr.2]
    have hcb_close : ∀ η > 0, ∀ᶠ k in atTop, ∀ m ∈ D.compSet i₀ k,
        (S (D.diag k)).position m ∈ Metric.closedBall x_c (3 * r) →
        ∃ z ∈ D.atlas.D i₀, dist ((S (D.diag k)).position m) z < η := by
      intro η hη
      let η' := min η (ρ₀ / 2)
      have hη'_pos : 0 < η' := lt_min hη (by positivity)
      have hcb_η : Metric.closedBall x_c (3 * r + η') ⊆ Metric.ball x₀ (4 * ρ₀) := by
        intro w hw
        rw [Metric.mem_ball]
        have h1 := Metric.mem_closedBall.mp hw
        have h2 := Metric.mem_ball.mp hx_c_B
        have h3 : η' ≤ ρ₀ / 2 := min_le_right _ _
        linarith [dist_triangle w x_c x₀, hr.2]
      have hsubU : Metric.closedBall x_c (3 * r + η') ⊆ D.atlas.U i₀ :=
        fun w hw ↦ (hball_prop w (hcb_η hw)).1.2
      have hΛ_sm : Λ (Metric.closedBall x_c (3 * r + η')) < ENNReal.ofReal (1 / 4) :=
        (measure_mono (hcb_η.trans Metric.ball_subset_closedBall)).trans_lt hΛ_4ρ₀
      filter_upwards [compSet_eventually_close_to_D_local D hΛ_vague i₀
        (by linarith [hr.1] : 0 < 3 * r) hη'_pos hsubU hΛ_sm] with k hk m hm hpos
      obtain ⟨z, hz, hdz⟩ := hk m hm hpos
      exact ⟨z, hz, hdz.trans_le (min_le_left _ _)⟩
    have hx_c_D : x_c ∈ D.atlas.D i₀ := by
      have h1 : y_c ∈ range (D.atlas.ιMap i₀) := (he_φ₀_src_sub hy_c.1).1.2
      obtain ⟨a, ha⟩ := h1
      have : x_c = G₀ a.val := by
        dsimp only [x_c]; rw [← ha, D.atlas.immersion_comp_ιMap]
      rw [this]
      exact (hchart₀.regular.2.2 a.val a.property).1.1
    refine ⟨hcb_3r_4, hball_π_tgt,
      fun z hz ↦ hr_ret_in_φ₀ z (hcb_3r_134 hz), ?_, hcb_close, ?_, ?_⟩
    -- (e.1) Eventual low-tilt area lower bound.
    · let T_open : Set (SurfacePlane E) :=
        {Q : SurfacePlane E | gaussTiltScore e₀ (1 / 256) Q.val < τ}
      let T_half : Set (SurfacePlane E) :=
        {Q : SurfacePlane E | gaussTiltScore e₀ (1 / 256) Q.val ≤ τ / 2}
      have hT_open : IsOpen T_open :=
        isOpen_lt ((contDiff_gaussTiltScore e₀ (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
          continuous_subtype_val) continuous_const
      have hT_half_compact : IsCompact T_half :=
        (isClosed_le ((contDiff_gaussTiltScore e₀ (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
          continuous_subtype_val) continuous_const).isCompact
      have hT_disj : Disjoint T_half T_openᶜ := by
        refine disjoint_compl_right_iff_subset.mpr fun Q hQ ↦ ?_
        exact lt_of_le_of_lt (show gaussTiltScore e₀ (1 / 256) Q.val ≤ τ / 2 from hQ) (half_lt_self hτ)
      obtain ⟨g_tilt, hg_one, hg_zero, _, hg_01⟩ :=
        exists_continuous_one_zero_of_isCompact hT_half_compact hT_open.isClosed_compl hT_disj
      let ρ_s : ℝ := (15 / 16 : ℝ) * (r / 4)
      have hρ_s_pos : 0 < ρ_s := by dsimp [ρ_s]; linarith [hr.1]
      let b_pos : ContDiffBump x_c :=
        { rIn := ρ_s
          rOut := r / 4
          rIn_pos := hρ_s_pos
          rIn_lt_rOut := by dsimp [ρ_s]; linarith [hr.1] }
      let f : SurfaceVarifoldPoint E → ℝ := fun q ↦ b_pos q.1 * g_tilt q.2
      have hf_cont : Continuous f :=
        (b_pos.continuous.comp continuous_fst).mul (g_tilt.continuous.comp continuous_snd)
      have hf_supp : HasCompactSupport f := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_closedBall x_c (r / 4)).prod isCompact_univ) fun q hq ↦ ?_
        refine ⟨?_, trivial⟩
        by_contra hnot
        have hdist : r / 4 < dist q.1 x_c := by simpa [Metric.mem_closedBall, not_le] using hnot
        apply hq
        change b_pos q.1 * g_tilt q.2 = 0
        rw [b_pos.zero_of_le_dist hdist.le, zero_mul]
      have hf_01 : ∀ q, 0 ≤ f q ∧ f q ≤ 1 := fun q ↦
        ⟨mul_nonneg (b_pos.nonneg' q.1) (hg_01 q.2).1,
          (mul_le_mul b_pos.le_one (hg_01 q.2).2 (hg_01 q.2).1 zero_le_one).trans_eq (one_mul 1)⟩
      have hball_r4_4 : Metric.ball x_c (r / 4) ⊆ Metric.ball x₀ (4 * ρ₀) :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hr.1]))).trans hcb_3r_4
      have hball_r4_Otilt : Metric.ball x_c (r / 4) ⊆ O_tilt :=
        fun z hz ↦ (hball_prop z (hball_r4_4 hz)).2.1
      have hball_r4_Uch : Metric.ball x_c (r / 4) ⊆ U_ch :=
        hball_r4_Otilt.trans inter_subset_left
      -- Mass of `D.sheetVarifold i₀` on `ball x_c (r / 4)` is finite and `≥ (25/36) * π * (r/4)^2` on `ball x_c ρ_s`.
      have hmass_restrict : ∀ B : Set E, MeasurableSet B → B ⊆ U_ch →
          surfaceVarifoldMass (D.sheetVarifold i₀) B = (μHE[2] : Measure E) (D.atlas.D i₀ ∩ B) := by
        intro B hB hBU
        calc surfaceVarifoldMass (D.sheetVarifold i₀) B
            = (surfaceVarifoldMass (D.sheetVarifold i₀)).restrict U_ch B := by
                rw [Measure.restrict_apply hB, inter_eq_self_of_subset_left hBU]
          _ = ((volume.withDensity (coareaAreaDensity G_ch V_ch)).restrict V_ch).map G_ch B := by
                rw [hMass_ch]
          _ = (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (D.sheetVarifold i₀)).support ∩ U_ch) B := by
                rw [hch.area]
          _ = (μHE[2] : Measure E) (D.atlas.D i₀ ∩ B) := by
                rw [← D.D_eq_support i₀, Measure.restrict_apply hB]
                congr 1; ext z; simp only [mem_inter_iff]
                exact ⟨fun ⟨hzB, hzD, _⟩ ↦ ⟨hzD, hzB⟩, fun ⟨hzD, hzB⟩ ↦ ⟨hzB, hzD, hBU hzB⟩⟩
      have hmass_fin : (D.sheetVarifold i₀) (Metric.ball x_c (r / 4) ×ˢ univ) ≠ ⊤ := by
        have h1 : (D.sheetVarifold i₀) (Metric.ball x_c (r / 4) ×ˢ univ) =
            surfaceVarifoldMass (D.sheetVarifold i₀) (Metric.ball x_c (r / 4)) := by
          rw [surfaceVarifoldMass, Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
          congr 1; ext q; simp
        rw [h1, hmass_restrict _ Metric.isOpen_ball.measurableSet hball_r4_Uch]
        have hsub_img : D.atlas.D i₀ ∩ Metric.ball x_c (r / 4) ⊆
            (H ∘ b_iso.symm) '' Metric.ball (b_iso (π₀ x_c)) (r / 4) := by
          rintro z ⟨hzD, hzB⟩
          obtain ⟨hπz_δ, hHz, _⟩ := hD_in_H z ⟨hzD, hball_r4_4 hzB⟩
          refine ⟨b_iso (π₀ z), ?_, ?_⟩
          · rw [Metric.mem_ball, b_iso.isometry.dist_eq, dist_eq_norm, ← map_sub]
            calc ‖π₀ (z - x_c)‖ ≤ ‖z - x_c‖ := hπ₀_norm_le _
              _ = dist z x_c := (dist_eq_norm z x_c).symm
              _ < r / 4 := Metric.mem_ball.mp hzB
          · simp [hHz]
        have hLip_H : LipschitzOnWith (9 / 8 : ℝ≥0) (H ∘ b_iso.symm) (Metric.ball (b_iso (π₀ x_c)) (r / 4)) := by
          refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
          have hu_in : ∀ w ∈ Metric.ball (b_iso (π₀ x_c)) (r / 4), b_iso.symm w ∈ Metric.ball (π₀ x₀) δ_H := by
            intro w hw
            rw [Metric.mem_ball]
            have h1 : dist (b_iso.symm w) (π₀ x_c) < r / 4 := by
              rw [← b_iso.isometry.dist_eq, b_iso.apply_symm_apply]; exact Metric.mem_ball.mp hw
            have h2 : dist (π₀ x_c) (π₀ x₀) < ρ₀ / 4 := by
              rw [dist_eq_norm, ← map_sub]
              calc ‖π₀ (x_c - x₀)‖ ≤ ‖x_c - x₀‖ := hπ₀_norm_le _
                _ = dist x_c x₀ := (dist_eq_norm x_c x₀).symm
                _ < ρ₀ / 4 := Metric.mem_ball.mp hx_c_B
            linarith [dist_triangle (b_iso.symm w) (π₀ x_c) (π₀ x₀), hr.2]
          have h := hH_lip (b_iso.symm w₁) (hu_in w₁ hw₁) (b_iso.symm w₂) (hu_in w₂ hw₂)
          rw [dist_eq_norm, dist_eq_norm, ← b_iso.symm.norm_map, ← map_sub] at *
          simpa using h
        have hle_img : (μHE[2] : Measure E) (D.atlas.D i₀ ∩ Metric.ball x_c (r / 4)) ≤
            ((9 / 8 : ℝ≥0) : ℝ≥0∞) ^ 2 * (μHE[2] : Measure ℂ) (Metric.ball (b_iso (π₀ x_c)) (r / 4)) := by
          refine (measure_mono hsub_img).trans ?_
          have h' := hLip_H.hausdorffMeasure_image_le (d := 2) (by norm_num)
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h'
          simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
          rw [mul_left_comm]
          gcongr
        refine ne_top_of_le_ne_top ?_ hle_img
        rw [euclideanHausdorffMeasure_two_complex]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) measure_ball_lt_top.ne
      have hmass_low : ENNReal.ofReal ((25 / 36 : ℝ) * Real.pi * (r / 4) ^ 2) ≤
          (D.sheetVarifold i₀) (Metric.ball x_c ρ_s ×ˢ T_half) := by
        have hfull : (D.sheetVarifold i₀) (Metric.ball x_c ρ_s ×ˢ T_half) =
            surfaceVarifoldMass (D.sheetVarifold i₀) (Metric.ball x_c ρ_s) := by
          have hρ_s_U : Metric.ball x_c ρ_s ⊆ U_ch :=
            (Metric.ball_subset_ball (by dsimp [ρ_s]; linarith [hr.1])).trans hball_r4_Uch
          have hρ_s_Otilt : Metric.ball x_c ρ_s ⊆ O_tilt :=
            (Metric.ball_subset_ball (by dsimp [ρ_s]; linarith [hr.1])).trans hball_r4_Otilt
          have hT_half_meas : MeasurableSet T_half :=
            (isClosed_le ((contDiff_gaussTiltScore e₀ (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
              continuous_subtype_val) continuous_const).measurableSet
          have h1 : (D.sheetVarifold i₀) (Metric.ball x_c ρ_s ×ˢ T_half) =
              ((D.sheetVarifold i₀).restrict (Prod.fst ⁻¹' U_ch)) (Metric.ball x_c ρ_s ×ˢ T_half) := by
            rw [Measure.restrict_apply (Metric.isOpen_ball.measurableSet.prod hT_half_meas)]
            congr 1; ext q; simp only [mem_inter_iff, mem_prod, mem_preimage]
            exact ⟨fun hq ↦ ⟨hq, hρ_s_U hq.1⟩, fun hq ↦ hq.1⟩
          have h2 : surfaceVarifoldMass (D.sheetVarifold i₀) (Metric.ball x_c ρ_s) =
              ((D.sheetVarifold i₀).restrict (Prod.fst ⁻¹' U_ch)) (Metric.ball x_c ρ_s ×ˢ univ) := by
            rw [Measure.restrict_apply (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ),
              surfaceVarifoldMass, Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
            congr 1; ext q; simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage]
            exact ⟨fun hq ↦ ⟨hq, hρ_s_U hq⟩, fun hq ↦ hq.1⟩
          rw [h1, h2, hMark_ch]
          have hcm := hch.continuous_marked.measurable
          rw [Measure.map_apply hcm (Metric.isOpen_ball.measurableSet.prod hT_half_meas),
            Measure.map_apply hcm (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)]
          congr 1; ext ⟨a', ha'⟩
          simp only [mem_preimage, mem_prod, mem_univ, and_true]
          refine and_iff_left_iff_imp.mpr fun haB ↦ ?_
          have hmem_Ot : G_ch a' ∈ O_tilt := hρ_s_Otilt haB
          have hpa : p_ch (G_ch a') = a' := hch.2.2.2.1 a' ha'
          obtain ⟨⟨a'', ha''⟩, ha''W, heq⟩ := show a' ∈ Subtype.val '' W_V_ch by
            simpa [hpa] using hmem_Ot.2
          have : a'' = a' := heq
          subst this
          exact (show gaussTiltScore e₀ (1 / 256) (hch.marked ⟨a'', ha''⟩).2.val < τ / 2 from ha''W.2).le
        rw [hfull, hmass_restrict _ Metric.isOpen_ball.measurableSet
          ((Metric.ball_subset_ball (by dsimp [ρ_s]; linarith [hr.1])).trans hball_r4_Uch)]
        have hsub_proj : Metric.ball (b_iso (π₀ x_c)) ((8 / 9 : ℝ) * ρ_s) ⊆
            (b_iso ∘ π₀) '' (D.atlas.D i₀ ∩ Metric.ball x_c ρ_s) := by
          intro w hw
          let u := b_iso.symm w
          have hu_dist : ‖u - π₀ x_c‖ < (8 / 9 : ℝ) * ρ_s := by
            rw [← b_iso.norm_map, map_sub, b_iso.apply_symm_apply]
            simpa [dist_eq_norm] using Metric.mem_ball.mp hw
          have hu_δ : u ∈ Metric.ball (π₀ x₀) δ_H := by
            rw [Metric.mem_ball]
            have h1 : dist u (π₀ x_c) < (8 / 9 : ℝ) * ρ_s := by rwa [dist_eq_norm]
            have h2 : dist (π₀ x_c) (π₀ x₀) < ρ₀ / 4 := by
              rw [dist_eq_norm, ← map_sub]
              calc ‖π₀ (x_c - x₀)‖ ≤ ‖x_c - x₀‖ := hπ₀_norm_le _
                _ = dist x_c x₀ := (dist_eq_norm x_c x₀).symm
                _ < ρ₀ / 4 := Metric.mem_ball.mp hx_c_B
            have h3 : (8 / 9 : ℝ) * ρ_s ≤ ρ₀ / 4 := by dsimp [ρ_s]; linarith [hr.2]
            linarith [dist_triangle u (π₀ x_c) (π₀ x₀)]
          have hxc_δ : π₀ x_c ∈ Metric.ball (π₀ x₀) δ_H := by
            rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
            calc ‖π₀ (x_c - x₀)‖ ≤ ‖x_c - x₀‖ := hπ₀_norm_le _
              _ = dist x_c x₀ := (dist_eq_norm x_c x₀).symm
              _ < ρ₀ / 4 := Metric.mem_ball.mp hx_c_B
              _ ≤ δ_H := by linarith
          have hH_xc : H (π₀ x_c) = x_c := (hD_in_H x_c ⟨hx_c_D, Metric.ball_subset_ball (by linarith) hx_c_B⟩).2.1
          have hHu_B : H u ∈ Metric.ball x_c ρ_s := by
            rw [Metric.mem_ball, dist_eq_norm, ← hH_xc]
            have h := hH_lip u hu_δ (π₀ x_c) hxc_δ
            linarith
          have hHu_D : H u ∈ D.atlas.D i₀ :=
            (hchart₀.regular.2.2 (e_ψ.symm u) (he_ψ_sub_V₀ (e_ψ.map_target (hδ_H_sub hu_δ)))).1.1
          refine ⟨H u, ⟨hHu_D, hHu_B⟩, ?_⟩
          simp [hH_proj u (hδ_H_sub hu_δ), u]
        have hLip_proj : LipschitzWith 1 (b_iso ∘ π₀) := by
          refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
          simp only [NNReal.coe_one, one_mul, dist_eq_norm, Function.comp_apply, ← map_sub]
          rw [b_iso.norm_map]
          exact hπ₀_norm_le _
        have hvol_eq : volume (Metric.ball (b_iso (π₀ x_c)) ((8 / 9 : ℝ) * ρ_s)) =
            ENNReal.ofReal ((25 / 36 : ℝ) * Real.pi * (r / 4) ^ 2) := by
          rw [Complex.volume_ball]
          have hsq_eq : (8 / 9 : ℝ) * ρ_s = (5 / 6 : ℝ) * (r / 4) := by dsimp [ρ_s]; ring
          rw [hsq_eq]
          rw [show ((NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi) by
            rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl]
          have h56_nn : 0 ≤ (5 / 6 : ℝ) * (r / 4) := by linarith [hr.1]
          rw [← ENNReal.ofReal_pow h56_nn, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1; ring
        calc ENNReal.ofReal ((25 / 36 : ℝ) * Real.pi * (r / 4) ^ 2)
            = (μHE[2] : Measure ℂ) (Metric.ball (b_iso (π₀ x_c)) ((8 / 9 : ℝ) * ρ_s)) := by
                rw [euclideanHausdorffMeasure_two_complex, hvol_eq]
          _ ≤ (μHE[2] : Measure ℂ) ((b_iso ∘ π₀) '' (D.atlas.D i₀ ∩ Metric.ball x_c ρ_s)) :=
                measure_mono hsub_proj
          _ ≤ (1 : ℝ≥0∞) ^ 2 * (μHE[2] : Measure E) (D.atlas.D i₀ ∩ Metric.ball x_c ρ_s) := by
                have h' := hLip_proj.hausdorffMeasure_image_le (d := 2) (by norm_num)
                  (D.atlas.D i₀ ∩ Metric.ball x_c ρ_s)
                rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                  ENNReal.coe_one, one_pow, one_mul] at h'
                rw [one_pow, one_mul]
                simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def,
                  smul_eq_mul]
                exact mul_le_mul_right h' _
          _ = (μHE[2] : Measure E) (D.atlas.D i₀ ∩ Metric.ball x_c ρ_s) := by simp
      have hf_int : Integrable f (D.sheetVarifold i₀) := by
        have hind_int : Integrable
            ((Metric.ball x_c (r / 4) ×ˢ (univ : Set (SurfacePlane E))).indicator
              (fun _ : SurfaceVarifoldPoint E ↦ (1 : ℝ))) (D.sheetVarifold i₀) := by
          rw [integrable_indicator_iff (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)]
          exact integrableOn_const (hs := hmass_fin)
        refine hind_int.mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_of_nonneg (hf_01 q).1]
        by_cases hq : q ∈ Metric.ball x_c (r / 4) ×ˢ (univ : Set (SurfacePlane E))
        · simp only [Set.indicator_of_mem hq]; exact (hf_01 q).2
        · simp only [Set.indicator_of_notMem hq]
          have hdist : r / 4 ≤ dist q.1 x_c := by
            have : q.1 ∉ Metric.ball x_c (r / 4) := fun h ↦ hq ⟨h, trivial⟩
            simpa [Metric.mem_ball, not_lt] using this
          change b_pos q.1 * g_tilt q.2 ≤ 0
          rw [b_pos.zero_of_le_dist hdist, zero_mul]
      have hlim_gt : (1 / 2 : ℝ) * Real.pi * (r / 4) ^ 2 < ∫ q, f q ∂(D.sheetVarifold i₀) := by
        have hT_half_meas : MeasurableSet T_half :=
          (isClosed_le ((contDiff_gaussTiltScore e₀ (by norm_num : (0 : ℝ) < 1 / 256)).continuous.comp
            continuous_subtype_val) continuous_const).measurableSet
        have hfin_s : (D.sheetVarifold i₀) (Metric.ball x_c ρ_s ×ˢ T_half) ≠ ⊤ :=
          ne_top_of_le_ne_top hmass_fin (measure_mono (prod_mono
            (Metric.ball_subset_ball (by dsimp [ρ_s]; linarith [hr.1])) (subset_univ _)))
        have hge := hf_int.measure_le_integral (s := Metric.ball x_c ρ_s ×ˢ T_half)
          (Eventually.of_forall fun q ↦ (hf_01 q).1)
          (fun q hq ↦ by
            change 1 ≤ b_pos q.1 * g_tilt q.2
            rw [b_pos.one_of_mem_closedBall (Metric.ball_subset_closedBall hq.1),
              show g_tilt q.2 = 1 from hg_one hq.2, mul_one])
        have hge_real : (25 / 36 : ℝ) * Real.pi * (r / 4) ^ 2 ≤ ∫ q, f q ∂(D.sheetVarifold i₀) := by
          have hnn : 0 ≤ ∫ q, f q ∂(D.sheetVarifold i₀) := integral_nonneg fun q ↦ (hf_01 q).1
          have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass_low.trans hge)
          rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hnn] at h
        have hpi := Real.pi_pos
        nlinarith [sq_pos_of_pos hr.1]
      have ht_f : Tendsto (fun k ↦ ∫ q, f q ∂((S (D.diag k)).partVarifold (D.compSet i₀ k)))
          atTop (𝓝 (∫ q, f q ∂(D.sheetVarifold i₀))) := by
        have hshift := D.tendsto_compSet i₀ f hf_cont hf_supp
        rw [← tendsto_add_atTop_iff_nat (D.tailIdx i₀)]
        simpa [Nat.add_comm] using hshift
      filter_upwards [ht_f.eventually (Ioi_mem_nhds hlim_gt)] with k hk
      let Vk := (S (D.diag k)).partVarifold (D.compSet i₀ k)
      have hfin_Vk : Vk (Metric.ball x_c (r / 4) ×ˢ T_open) ≠ ⊤ := by
        let _ : IsFiniteMeasureOnCompacts (S (D.diag k)).area := (S (D.diag k)).area_compact_finite
        have hfm : Measurable (fun x : M ↦ ((S (D.diag k)).position x, (S (D.diag k)).tangentPlane x)) :=
          (S (D.diag k)).proper.continuous.measurable.prodMk (S (D.diag k)).continuous_tangentPlane.measurable
        dsimp only [Vk, ProperImmersedSurfaceSlice.partVarifold, materialSurfaceVarifold]
        rw [Measure.map_apply hfm (Metric.isOpen_ball.measurableSet.prod hT_open.measurableSet),
          Measure.restrict_apply (hfm (Metric.isOpen_ball.measurableSet.prod hT_open.measurableSet))]
        exact ne_top_of_le_ne_top
          ((S (D.diag k)).proper.isCompact_preimage (isCompact_closedBall x_c (r / 4))).measure_lt_top.ne
          (measure_mono (fun x hx ↦ Metric.ball_subset_closedBall hx.1.1))
      have hint_le : ENNReal.ofReal (∫ q, f q ∂Vk) ≤ Vk (Metric.ball x_c (r / 4) ×ˢ T_open) := by
        refine integral_le_measure (fun q _ ↦ (hf_01 q).2) fun q hq ↦ ?_
        change b_pos q.1 * g_tilt q.2 ≤ 0
        by_cases h1 : q.1 ∈ Metric.ball x_c (r / 4)
        · have h2 : q.2 ∈ T_openᶜ := fun h ↦ hq ⟨h1, h⟩
          rw [show g_tilt q.2 = 0 from hg_zero h2, mul_zero]
        · have hdist : r / 4 ≤ dist q.1 x_c := by simpa [Metric.mem_ball, not_lt] using h1
          rw [b_pos.zero_of_le_dist hdist, zero_mul]
      have hGood_eq : Vk (Metric.ball x_c (r / 4) ×ˢ T_open) =
          (S (D.diag k)).area
            (D.compSet i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x_c (r / 4) ∩
              {z | (S (D.diag k)).gaussTilt e₀ (1 / 256) z < τ}) := by
        have hfm : Measurable (fun x : M ↦ ((S (D.diag k)).position x, (S (D.diag k)).tangentPlane x)) :=
          (S (D.diag k)).proper.continuous.measurable.prodMk (S (D.diag k)).continuous_tangentPlane.measurable
        dsimp only [Vk, ProperImmersedSurfaceSlice.partVarifold, materialSurfaceVarifold]
        rw [Measure.map_apply hfm (Metric.isOpen_ball.measurableSet.prod hT_open.measurableSet),
          Measure.restrict_apply (hfm (Metric.isOpen_ball.measurableSet.prod hT_open.measurableSet))]
        congr 1; ext x; simp [T_open, ProperImmersedSurfaceSlice.gaussTilt]; tauto
      rw [← hGood_eq]
      exact (ENNReal.ofReal_le_ofReal hk.le).trans hint_le
    -- (e.3) Sphere projection separation.
    · filter_upwards [hcb_close (r / 20) (by linarith [hr.1])] with k hk y hy u hu m hm hsph
      let w := (S (D.diag k)).position m
      have hwy : dist w y = r * u := Metric.mem_sphere.mp hsph
      have hwc : dist w x_c ≤ 3 * r := by
        have h1 := Metric.mem_ball.mp hy
        have h2 := dist_triangle w y x_c
        nlinarith [hr.1, hu.2]
      obtain ⟨z, hzD, hwz⟩ := hk m hm (Metric.mem_closedBall.mpr hwc)
      have hz4 : z ∈ Metric.ball x₀ (4 * ρ₀) := by
        rw [Metric.mem_ball]
        have h1 := Metric.mem_ball.mp hx_c_B
        have h2 := dist_triangle z w x_c
        have h3 := dist_triangle z x_c x₀
        rw [dist_comm z w] at h2
        linarith [hr.2]
      have hxc4 : x_c ∈ Metric.ball x₀ (4 * ρ₀) := Metric.ball_subset_ball (by linarith) hx_c_B
      have hlip_z : ‖z - x_c‖ ≤ (9 / 8 : ℝ) * ‖π₀ (z - x_c)‖ := by
        obtain ⟨hπ₁, hH₁, _⟩ := hD_in_H z ⟨hzD, hz4⟩
        obtain ⟨hπ₂, hH₂, _⟩ := hD_in_H x_c ⟨hx_c_D, hxc4⟩
        have h := hH_lip (π₀ z) hπ₁ (π₀ x_c) hπ₂
        rwa [hH₁, hH₂, ← map_sub] at h
      have hzc_low : (7 / 10 : ℝ) * r < dist z x_c := by
        have h1 := Metric.mem_ball.mp hy
        have h2 := dist_triangle w z x_c
        have h3 := dist_triangle w x_c y
        rw [dist_comm x_c y] at h3
        nlinarith [hr.1, hu.1]
      have hπz_low : (28 / 45 : ℝ) * r < dist (π₀ z) (π₀ x_c) := by
        rw [dist_eq_norm, ← map_sub]
        rw [dist_eq_norm] at hzc_low
        linarith
      have hπwz : dist (π₀ w) (π₀ z) < r / 20 := by
        rw [dist_eq_norm, ← map_sub]
        calc ‖π₀ (w - z)‖ ≤ ‖w - z‖ := hπ₀_norm_le _
          _ = dist w z := (dist_eq_norm w z).symm
          _ < r / 20 := hwz
      have htri := dist_triangle (π₀ z) (π₀ w) (π₀ x_c)
      rw [dist_comm (π₀ z) (π₀ w)] at htri
      linarith [hr.1]
    -- (e.4) Eventual retraction closeness on `closedBall x_c (3 * r)`.
    · intro ε' hε'
      let η := min (ε' / 3) (ρ₀ / 2)
      have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      filter_upwards [hcb_close η hη_pos] with k hk m hm hpos
      let w := (S (D.diag k)).position m
      obtain ⟨z, hzD, hwz⟩ := hk m hm hpos
      have hw4 : w ∈ Metric.ball x₀ (4 * ρ₀) := hcb_3r_4 hpos
      have hz4 : z ∈ Metric.ball x₀ (4 * ρ₀) := by
        rw [Metric.mem_ball]
        have h1 : w ∈ Metric.ball x₀ ((13 / 4 : ℝ) * ρ₀) := hcb_3r_134 hpos
        have h2 := Metric.mem_ball.mp h1
        have h3 : η ≤ ρ₀ / 2 := min_le_right _ _
        have htri := dist_triangle z w x₀
        rw [dist_comm z w] at htri
        linarith
      obtain ⟨_, _, y_z, hy_z_ret, hy_z_eq⟩ := hD_in_H z ⟨hzD, hz4⟩
      have hFz : F_ret z = z := by
        change D.atlas.immersion (r_ret z) = z
        rw [← hy_z_eq, hleft_ret y_z hy_z_ret]
      have hlip := hF_ret_lip w hw4 z hz4
      rw [hFz] at hlip
      have htri := dist_triangle (F_ret w) z w
      rw [dist_comm z w] at htri
      have hη_ε : η ≤ ε' / 3 := min_le_left _ _
      change dist (F_ret w) w < ε'
      linarith

/-- The low-tilt area estimate at the standard threshold `1 / 128`. -/
public theorem exists_limit_plane_and_normalRetraction_patch
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (Λ : Measure E) [Λ.Regular]
    (hΛ_vague : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    (y₀ : D.atlas.manifold) (i₀ : D.atlas.ι) (hy₀ : y₀ ∈ range (D.atlas.ιMap i₀))
    (hSmall : Λ {D.atlas.immersion y₀} < ENNReal.ofReal (1 / 4)) :
    let x₀ := D.atlas.immersion y₀
    ∃ (U_ret : Set D.atlas.manifold) (t_ret : Set E) (r_ret : E → D.atlas.manifold)
      (T₀ : SurfacePlane E) (e₀ : Fin 2 → E) (P₀ : Submodule ℝ E)
      (b_iso : P₀ ≃ₗᵢ[ℝ] ℂ) (coord : P₀ ≃ₗᵢ[ℝ] E2)
      (e_φ₀ : OpenPartialHomeomorph D.atlas.manifold P₀)
      (ρ₀ : ℝ) (W_y₀ : Set D.atlas.manifold),
      -- Moving-normal retraction properties
      IsOpen U_ret ∧ y₀ ∈ U_ret ∧ IsOpen t_ret ∧ x₀ ∈ t_ret ∧
      D.atlas.immersion '' U_ret ⊆ t_ret ∧
      ContMDiffOn 𝓘(ℝ, E) IP ∞ r_ret t_ret ∧
      (∀ y ∈ U_ret, r_ret (D.atlas.immersion y) = y) ∧
      (∀ z ∈ t_ret, r_ret z ∈ U_ret ∧
        z - D.atlas.immersion (r_ret z) ∈ TauCeti.normalSubspace IP D.atlas.immersion (r_ret z)) ∧
      -- Tangent plane, frame, and linear isometries
      Orthonormal ℝ e₀ ∧ Submodule.span ℝ (range e₀) = P₀ ∧ P₀.starProjection = T₀.val ∧
      (∀ i : Fin 2, (b_iso.symm (Complex.orthonormalBasisOneI i) : E) = e₀ i) ∧
      (∀ i : Fin 2, (coord.symm (EuclideanSpace.single i 1) : E) = e₀ i) ∧
      0 < ρ₀ ∧ IsOpen W_y₀ ∧ y₀ ∈ W_y₀ ∧
      W_y₀ ⊆ e_φ₀.source ∧ D.atlas.immersion '' W_y₀ ⊆ Metric.ball x₀ (ρ₀ / 4) ∧
      -- (a) Ball containment in tubular retraction domain and chart window
      Metric.ball x₀ (4 * ρ₀) ⊆ t_ret ∩ D.atlas.U i₀ ∧
      -- (b) `(1 / 8)`-Lipschitz graph property of `D.atlas.D i₀` over `P₀`
      (∀ z₁ ∈ D.atlas.D i₀ ∩ Metric.ball x₀ (4 * ρ₀),
        ∀ z₂ ∈ D.atlas.D i₀ ∩ Metric.ball x₀ (4 * ρ₀),
          ‖z₁ - z₂‖ ≤ (9 / 8 : ℝ) * ‖P₀.orthogonalProjectionOnto (z₁ - z₂)‖) ∧
      -- (c) Retraction derivative, normal-fiber tilt, and projected Lipschitz bound
      fderiv ℝ (D.atlas.immersion ∘ r_ret) x₀ = T₀.val ∧
      (∀ z ∈ Metric.ball x₀ (4 * ρ₀),
        ‖fderiv ℝ (D.atlas.immersion ∘ r_ret) z - T₀.val‖ ≤ 1 / 32) ∧
      (∀ z ∈ Metric.ball x₀ (4 * ρ₀),
        ∀ n ∈ TauCeti.normalSubspace IP D.atlas.immersion (r_ret z),
          ‖P₀.orthogonalProjectionOnto n‖ ≤ (1 / 16 : ℝ) * ‖n‖) ∧
      (∀ z₁ ∈ Metric.ball x₀ (3 * ρ₀), ∀ z₂ ∈ Metric.ball x₀ (3 * ρ₀),
        dist (P₀.orthogonalProjectionOnto (D.atlas.immersion (r_ret z₁)))
          (P₀.orthogonalProjectionOnto (D.atlas.immersion (r_ret z₂))) ≤
          (33 / 32 : ℝ) * dist z₁ z₂) ∧
      -- (d) Local `C^∞` limit projection chart
      y₀ ∈ e_φ₀.source ∧
      e_φ₀.source ⊆ U_ret ∩ range (D.atlas.ιMap i₀) ∩
        D.atlas.immersion ⁻¹' Metric.ball x₀ (4 * ρ₀) ∧
      Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀) ⊆ e_φ₀.target ∧
      EqOn e_φ₀ (P₀.orthogonalProjectionOnto ∘ D.atlas.immersion) e_φ₀.source ∧
      ContMDiffOn IP 𝓘(ℝ, P₀) ∞ e_φ₀ e_φ₀.source ∧
      ContMDiffOn 𝓘(ℝ, P₀) IP ∞ e_φ₀.symm e_φ₀.target ∧
      (∀ u₁ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀),
        ∀ u₂ ∈ Metric.ball (P₀.orthogonalProjectionOnto x₀) (2 * ρ₀),
          ‖D.atlas.immersion (e_φ₀.symm u₁) - D.atlas.immersion (e_φ₀.symm u₂)‖ ≤
            2 * ‖u₁ - u₂‖) ∧
      (∀ z ∈ Metric.ball x₀ (3 * ρ₀), r_ret z ∈ e_φ₀.source) ∧
      -- (e) Uniform low-tilt area, Hausdorff closeness, sphere separation, and retraction closeness
      (∀ y_c ∈ W_y₀, ∀ r ∈ Ioc (0 : ℝ) ρ₀,
        let x_c := D.atlas.immersion y_c
        Metric.closedBall x_c (3 * r) ⊆ Metric.ball x₀ (4 * ρ₀) ∧
        Metric.ball (P₀.orthogonalProjectionOnto x_c) r ⊆ e_φ₀.target ∧
        (∀ z ∈ Metric.closedBall x_c (3 * r), r_ret z ∈ e_φ₀.source) ∧
        (∀ᶠ k in atTop,
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.pi * (r / 4) ^ 2) ≤
            (S (D.diag k)).area
              (D.compSet i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x_c (r / 4) ∩
                {z | (S (D.diag k)).gaussTilt e₀ (1 / 256) z < 1 / 128})) ∧
        (∀ η > 0, ∀ᶠ k in atTop, ∀ m ∈ D.compSet i₀ k,
          (S (D.diag k)).position m ∈ Metric.closedBall x_c (3 * r) →
          ∃ z ∈ D.atlas.D i₀, dist ((S (D.diag k)).position m) z < η) ∧
        (∀ᶠ k in atTop, ∀ y ∈ Metric.ball x_c (r / 4), ∀ u ∈ Ioo (1 : ℝ) 2,
          ∀ m ∈ D.compSet i₀ k,
            (S (D.diag k)).position m ∈ Metric.sphere y (r * u) →
            r / 2 < dist (P₀.orthogonalProjectionOnto ((S (D.diag k)).position m))
              (P₀.orthogonalProjectionOnto x_c)) ∧
        (∀ ε' > 0, ∀ᶠ k in atTop, ∀ m ∈ D.compSet i₀ k,
          (S (D.diag k)).position m ∈ Metric.closedBall x_c (3 * r) →
          dist (D.atlas.immersion (r_ret ((S (D.diag k)).position m)))
            ((S (D.diag k)).position m) < ε')) :=
  exists_limit_plane_and_normalRetraction_patch_of_pos D Λ hΛ_vague y₀ i₀ hy₀ hSmall
    (by norm_num : (0 : ℝ) < 1 / 128)

end MainTheorem

end LeanGeometry.Ilmanen1995
