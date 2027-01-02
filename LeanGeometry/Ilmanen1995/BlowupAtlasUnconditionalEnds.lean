module

public import LeanGeometry.Ilmanen1995.BlowupAtlasWeakMacroComponents
import all LeanGeometry.Ilmanen1995.BlowupAtlasWeakMacroComponents
public import LeanGeometry.Ilmanen1995.EmbeddedEndMacroSubsequence
public import LeanGeometry.Ilmanen1995.EmbeddedEndMacroMassBalance
public import LeanGeometry.Ilmanen1995.LocalComponentSum
public import LeanGeometry.Ilmanen1995.PlaneSumSupport
public import LeanGeometry.Ilmanen1995.UniformStationaryDisks
public import LeanGeometry.Ilmanen1995.LocalMovingPlaneLimits
import all LeanGeometry.Ilmanen1995.BlowupAtlasMacroComponents
import all LeanGeometry.Ilmanen1995.BlowupAtlasRadialPunctureFilling
import all LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import all LeanGeometry.Ilmanen1995.EmbeddedEndTransverseGraphs
import all LeanGeometry.Ilmanen1995.EmbeddedEndPlaneSumFlatness
import all LeanGeometry.Ilmanen1995.VagueCompactness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Completely Unconditional Theorem 1 Branched-End Closure (Zero Hook Parameters)

Eliminates `hflat_at` from `BlowupAtlasWeakMacroComponents.lean` in arbitrary finite ambient
dimension `E` using subsequential rescaled macro unit components, local stationarity
and monotonicity, integer-density sheet counting, uniform-disk rigidity, and
Portmanteau flatness transfer into `exists_unit_normal_dist_le_of_height_flat`.

Exports:
1. `unconditional_exists_radialSq_regular_radius_at_concentration_point`
2. `unconditional_theorem1_punctureFilling`
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology Metric TauCeti
open scoped ContDiff InnerProductSpace Manifold ENNReal NNReal
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

/-! ## Section 1: Local Stationarity, Monotonicity, Density-1 Rigidity & Flatness Transfer -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Rescaling identity for `surfaceVarifoldMass` of `parabolicSurfaceVarifoldRescale q r W`
on any measurable set `B : Set E`. -/
private theorem surfaceVarifoldMass_parabolicRescale_apply
    {W : Measure (SurfaceVarifoldPoint E)} (q : E) {r : ℝ} (_hr : 0 < r)
    {B : Set E} (hB : MeasurableSet B) :
    surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q r W) B =
      ENNReal.ofReal (r⁻¹ ^ 2) * surfaceVarifoldMass W ((fun z : E ↦ r⁻¹ • (z - q)) ⁻¹' B) := by
  let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (r⁻¹ • (p.1 - q), p.2)
  have hg_meas : Measurable g :=
    (((continuous_fst.sub continuous_const).const_smul r⁻¹).prodMk continuous_snd).measurable
  have hmeas_sub : Measurable (fun z : E ↦ r⁻¹ • (z - q)) :=
    ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
  rw [surfaceVarifoldMass, Measure.map_apply measurable_fst hB,
    parabolicSurfaceVarifoldRescale, smul_apply, smul_eq_mul,
    Measure.map_apply hg_meas (hB.preimage measurable_fst),
    surfaceVarifoldMass, Measure.map_apply measurable_fst (hB.preimage hmeas_sub)]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem preimage_ball_parabolicRescale
    (q z : E) {r t : ℝ} (hr : 0 < r) :
    (fun x : E ↦ r⁻¹ • (x - q)) ⁻¹' ball z t = ball (q + r • z) (r * t) := by
  ext x
  simp only [mem_preimage, mem_ball, dist_eq_norm]
  have heq : x - (q + r • z) = r • (r⁻¹ • (x - q) - z) := by
    rw [smul_sub, smul_inv_smul₀ hr.ne']; abel
  rw [heq, norm_smul, Real.norm_of_nonneg hr.le]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hr, fun h ↦ lt_of_mul_lt_mul_left h hr.le⟩

/-- Shifting a rescaled varifold commutes with shifting the test vector field. -/
private theorem parabolicSurfaceVarifoldRescale_translate_eq
    (q u : E) {r : ℝ} (hr : 0 < r) (V : Measure (SurfaceVarifoldPoint E)) :
    parabolicSurfaceVarifoldRescale (q + r • u) r V =
      parabolicSurfaceVarifoldRescale u 1 (parabolicSurfaceVarifoldRescale q r V) := by
  let g₁ : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (r⁻¹ • (p.1 - q), p.2)
  let g₂ : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ ((1 : ℝ)⁻¹ • (p.1 - u), p.2)
  let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E :=
    fun p ↦ (r⁻¹ • (p.1 - (q + r • u)), p.2)
  have hg₁ : Measurable g₁ :=
    (((continuous_fst.sub continuous_const).const_smul r⁻¹).prodMk continuous_snd).measurable
  have hg₂ : Measurable g₂ :=
    (((continuous_fst.sub continuous_const).const_smul (1 : ℝ)⁻¹).prodMk continuous_snd).measurable
  have hcomp : g₂ ∘ g₁ = g := by
    funext ⟨x, P⟩
    ext
    · change (1 : ℝ)⁻¹ • (r⁻¹ • (x - q) - u) = r⁻¹ • (x - (q + r • u))
      rw [inv_one, one_smul, smul_sub, smul_sub, smul_add, inv_smul_smul₀ hr.ne']
      abel
    · rfl
  change ENNReal.ofReal (r⁻¹ ^ 2) • Measure.map g V =
    ENNReal.ofReal ((1 : ℝ)⁻¹ ^ 2) • Measure.map g₂ (ENNReal.ofReal (r⁻¹ ^ 2) • Measure.map g₁ V)
  simp only [inv_one, one_pow, ENNReal.ofReal_one, one_smul]
  rw [Measure.map_smul _ hg₂.aemeasurable, Measure.map_map hg₂ hg₁, hcomp]

/-- If `V n` satisfies `IsWeakStaticSurfaceShrinkerOn (V n) (ball (q + r n • u) (r n * R_U))`
with `r n → 0⁺` and `parabolicSurfaceVarifoldRescale q (r n) (V n) → C_lim` vaguely, then
`C_lim` is stationary on `ball u R_U`. -/
private theorem firstVariation_eq_zero_of_rescaled_weak_limits
    {V : ℕ → Measure (SurfaceVarifoldPoint E)} {C_lim : Measure (SurfaceVarifoldPoint E)}
    [∀ n, (V n).Regular] [C_lim.Regular]
    {q u : E} {r : ℕ → ℝ} {R_U : ℝ}
    (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0))
    (hweak : ∀ n, IsWeakStaticSurfaceShrinkerOn (V n) (ball (q + r n • u) (r n * R_U)))
    (hconv : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) (V n)) atTop C_lim)
    {Y : E → E} (hY : ContDiff ℝ 1 Y) (hYc : HasCompactSupport Y)
    (hYS : tsupport Y ⊆ ball u R_U) :
    surfaceVarifoldFirstVariation C_lim Y = 0 := by
  by_cases hR_nn : R_U ≤ 0
  · have hY0 : Y = 0 := by
      ext x
      have hx : x ∉ tsupport Y := fun hx ↦ by
        have := hYS hx
        rw [ball_eq_empty.mpr hR_nn] at this
        exact this
      simp [image_eq_zero_of_notMem_tsupport hx]
    rw [hY0]
    simp [surfaceVarifoldFirstVariation, surfaceVarifoldDivergence]
  have hR_pos : 0 < R_U := lt_of_not_ge hR_nn
  let Y' : E → E := fun z ↦ Y (z + u)
  have hY' : ContDiff ℝ 1 Y' := hY.comp (contDiff_id.add contDiff_const)
  have hY'c : HasCompactSupport Y' := hYc.comp_homeomorph (Homeomorph.addRight u)
  have hY'S : tsupport Y' ⊆ ball (0 : E) R_U := by
    have hpre : tsupport Y' = (fun z ↦ z + u) ⁻¹' tsupport Y :=
      tsupport_comp_eq_preimage Y (Homeomorph.addRight u)
    intro z hz
    rw [hpre, mem_preimage] at hz
    have := mem_ball.mp (hYS hz)
    rw [mem_ball, dist_zero_right]
    simpa [dist_eq_norm] using this
  obtain ⟨B, hB⟩ := hY'c.exists_bound_of_continuous hY'.continuous
  let _ : ∀ n, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n))) :=
    fun n ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) (V n)
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  obtain ⟨M, hM⟩ := hconv.surfaceVarifoldMass.exists_uniform_compact_mass
    (isCompact_closedBall u R_U) 0
  have hfv_lim : Tendsto
      (fun n ↦ surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale q (r n) (V n)) Y)
      atTop (𝓝 (surfaceVarifoldFirstVariation C_lim Y)) := hconv.firstVariation hY hYc
  have hbd_lim : Tendsto
      (fun n ↦ ((r n / 2) * (‖q + r n • u‖ + r n * R_U) * max B 0) * (M : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖q + r n • u‖) atTop (𝓝 ‖q‖) := by
      have := ((tendsto_const_nhds (x := q)).add (hz.smul (tendsto_const_nhds (x := u)))).norm
      simpa using this
    have h2 : Tendsto (fun n ↦ (r n / 2) * (‖q + r n • u‖ + r n * R_U)) atTop (𝓝 0) := by
      simpa using (hz.div_const 2).mul (h1.add (hz.mul_const R_U))
    simpa using (h2.mul_const (max B 0)).mul_const (M : ℝ)
  apply abs_eq_zero.mp
  refine tendsto_nhds_unique hfv_lim.abs
    (squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hbd_lim)
  have hshift_fv : surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale q (r n) (V n)) Y =
      surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale (q + r n • u) (r n) (V n)) Y' := by
    rw [parabolicSurfaceVarifoldRescale_translate_eq q u (hr n) (V n),
      surfaceVarifoldFirstVariation_parabolicSurfaceVarifoldRescale u 1 _ hY']
    simp only [inv_one, one_smul, one_mul, Y', sub_add_cancel]
  rw [hshift_fv]
  have habs := (hweak n).abs_firstVariation_spatialRescale_le (q + r n • u) (hr n) hY'
    hY'S (Subset.refl _) (fun x _ ↦ (hB x).trans (le_max_left B 0))
  have hmass_eq : (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale (q + r n • u) (r n) (V n))).real
      (ball (0 : E) R_U) =
      (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n))).real (ball u R_U) := by
    rw [parabolicSurfaceVarifoldRescale_translate_eq q u (hr n) (V n), Measure.real, Measure.real,
      surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball u 0 zero_lt_one]
    simp only [inv_one, one_pow, ENNReal.ofReal_one, one_mul, smul_zero, add_zero]
  rw [hmass_eq] at habs
  have hmass_le : (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n))).real (ball u R_U) ≤ M := by
    rw [Measure.real]
    have h1 : surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n)) (ball u R_U) ≤ M :=
      (measure_mono ball_subset_closedBall).trans (hM n)
    exact ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg M) (by simpa using h1)
  have hc_nn : 0 ≤ (r n / 2) * (‖q + r n • u‖ + r n * R_U) * max B 0 :=
    mul_nonneg (mul_nonneg (half_pos (hr n)).le
      (add_nonneg (norm_nonneg _) (mul_nonneg (hr n).le hR_pos.le))) (le_max_right B 0)
  exact habs.trans (mul_le_mul_of_nonneg_left hmass_le hc_nn)

/-- Monotonicity of open-ball area ratio `s ↦ μ.real (ball w s) / (π * s²)` for a vague limit
`C_lim` of rescaled weak static shrinkers on `ball (q + r n • u) (r n * R_U)`. -/
private theorem limit_ball_ratio_mono_on
    {V : ℕ → Measure (SurfaceVarifoldPoint E)} {C_lim : Measure (SurfaceVarifoldPoint E)}
    [∀ n, (V n).Regular] [C_lim.Regular]
    {q u : E} {r : ℕ → ℝ} {R_U : ℝ}
    (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0))
    (hweak : ∀ n, IsWeakStaticSurfaceShrinkerOn (V n) (ball (q + r n • u) (r n * R_U)))
    (hconv : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) (V n)) atTop C_lim)
    {w : E} {R : ℝ} (hSub : ball w R ⊆ ball u R_U)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ ≤ R) :
    (surfaceVarifoldMass C_lim).real (ball w s₁) / (Real.pi * s₁ ^ 2) ≤
      (surfaceVarifoldMass C_lim).real (ball w s₂) / (Real.pi * s₂ ^ 2) := by
  let μ := surfaceVarifoldMass C_lim
  let _ : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass C_lim
  let μ_n (n : ℕ) := surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n))
  let _ : ∀ n, IsFiniteMeasureOnCompacts (μ_n n) :=
    fun n ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) (V n)
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hcb_step : ∀ s' ∈ Ioo s₁ s₂,
      μ.real (ball w s₁) / (Real.pi * s₁ ^ 2) ≤
        μ.real (closedBall w s') / (Real.pi * s' ^ 2) := by
    intro s' hs'
    have hs'_pos : 0 < s' := hs₁.trans hs'.1
    have hfin1 : μ (ball w s₁) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
        (isCompact_closedBall w s₁).measure_lt_top).ne
    have hfin2 : μ (closedBall w s') ≠ ⊤ :=
      (isCompact_closedBall w s').measure_lt_top.ne
    by_contra hlt
    push Not at hlt
    let r₁_val : ℝ := μ.real (ball w s₁) / (Real.pi * s₁ ^ 2)
    let r₂_val : ℝ := μ.real (closedBall w s') / (Real.pi * s' ^ 2)
    let δ : ℝ := (r₁_val - r₂_val) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let ratio_bot : ℝ := r₁_val - δ
    let ratio_top : ℝ := r₂_val + δ
    have hgap : ratio_top < ratio_bot := by dsimp only [ratio_top, ratio_bot, δ]; linarith
    have hratio_bot_pos : 0 < ratio_bot := by
      have : 0 ≤ r₂_val := div_nonneg ENNReal.toReal_nonneg (by positivity)
      linarith
    have h1_lt : ENNReal.ofReal (ratio_bot * (Real.pi * s₁ ^ 2)) < μ (ball w s₁) := by
      rw [← ENNReal.ofReal_toReal hfin1]
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        have hpos : 0 < Real.pi * s₁ ^ 2 := by positivity
        have : 0 < r₁_val := by linarith
        exact (div_pos_iff_of_pos_right hpos).mp this)).mpr (by
        have hpos : 0 < Real.pi * s₁ ^ 2 := by positivity
        have heq : ratio_bot * (Real.pi * s₁ ^ 2) = μ.real (ball w s₁) - δ * (Real.pi * s₁ ^ 2) := by
          dsimp only [ratio_bot, r₁_val]; field_simp [hpos.ne']
        rw [heq, Measure.real]; nlinarith)
    have h2_gt : μ (closedBall w s') < ENNReal.ofReal (ratio_top * (Real.pi * s' ^ 2)) := by
      rw [← ENNReal.ofReal_toReal hfin2]
      have hpos : 0 < Real.pi * s' ^ 2 := by positivity
      have heq : ratio_top * (Real.pi * s' ^ 2) = μ.real (closedBall w s') + δ * (Real.pi * s' ^ 2) := by
        dsimp only [ratio_top, r₂_val]; field_simp [hpos.ne']
      rw [heq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        have : 0 ≤ μ.real (closedBall w s') := ENNReal.toReal_nonneg
        positivity)).mpr (by rw [Measure.real]; nlinarith)
    have hev1 := eventually_measure_open_gt_of_vague_tendsto' hconv.surfaceVarifoldMass isOpen_ball h1_lt
    have hev2 := eventually_measure_compact_lt_of_vague_tendsto hconv.surfaceVarifoldMass
      (isCompact_closedBall w s') h2_gt
    have ht_exp : Tendsto (fun n ↦ Real.exp (((‖q + r n • w‖ + 1) / 2) * (r n * s')))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun n ↦ ‖q + r n • w‖) atTop (𝓝 ‖q‖) := by
        have := ((tendsto_const_nhds (x := q)).add (hz.smul (tendsto_const_nhds (x := w)))).norm
        simpa using this
      simpa using (((h1.add_const 1).div_const 2).mul (hz.mul_const s')).rexp
    have hev_cmp : ∀ᶠ n in atTop,
        Real.exp (((‖q + r n • w‖ + 1) / 2) * (r n * s')) * ratio_top < ratio_bot :=
      (by simpa using ht_exp.mul_const ratio_top : Tendsto _ atTop (𝓝 ratio_top)).eventually
        (gt_mem_nhds hgap)
    have hev_r1 := (by simpa using hz.mul_const s₂ : Tendsto (fun n ↦ r n * s₂) atTop (𝓝 0)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨n, hn1, hn2, hcmp, hr1⟩ := (hev1.and (hev2.and (hev_cmp.and hev_r1))).exists
    have hrn : 0 < r n := hr n
    have hsub_n : ball (q + r n • w) (r n * s₂) ⊆ ball (q + r n • u) (r n * R_U) := by
      intro z hzm
      rw [mem_ball, dist_eq_norm] at hzm
      have hwz : w + (r n)⁻¹ • (z - (q + r n • w)) ∈ ball w R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hrn.le)]
        calc (r n)⁻¹ * ‖z - (q + r n • w)‖ < (r n)⁻¹ * (r n * s₂) :=
              mul_lt_mul_of_pos_left hzm (inv_pos.mpr hrn)
          _ = s₂ := by field_simp [hrn.ne']
          _ ≤ R := hs₂
      have := mem_ball.mp (hSub hwz)
      rw [mem_ball, dist_eq_norm]
      have heq : z - (q + r n • u) = r n • (w + (r n)⁻¹ • (z - (q + r n • w)) - u) := by
        rw [smul_sub, smul_add, smul_inv_smul₀ hrn.ne']; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hrn.le]
      exact mul_lt_mul_of_pos_left (by rwa [dist_eq_norm] at this) hrn
    have hmono := (hweak n).corrected_ratio_mono hsub_n hr1.le
      ⟨mul_pos hrn hs₁, mul_lt_mul_of_pos_left hs₁₂ hrn⟩
      ⟨mul_pos hrn hs'_pos, mul_lt_mul_of_pos_left hs'.2 hrn⟩
      (mul_le_mul_of_nonneg_left hs'.1.le hrn.le)
    have h1_le_exp : 1 ≤ Real.exp (((‖q + r n • w‖ + 1) / 2) * (r n * s₁)) :=
      Real.one_le_exp (by positivity [norm_nonneg (q + r n • w), hrn.le, hs₁.le])
    have hball_eq : ∀ t : ℝ, 0 < t →
        (surfaceVarifoldMass (V n)).real (ball (q + r n • w) (r n * t)) / (Real.pi * (r n * t) ^ 2) =
          (μ_n n).real (ball w t) / (Real.pi * t ^ 2) := by
      intro t _
      rw [Measure.real, Measure.real,
        surfaceVarifoldMass_parabolicRescale_apply q hrn isOpen_ball.measurableSet,
        preimage_ball_parabolicRescale q w hrn,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
      field_simp [hrn.ne', Real.pi_ne_zero]
    have hfin_n1 : μ_n n (ball w s₁) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
        (isCompact_closedBall w s₁).measure_lt_top).ne
    have hfin_n2 : μ_n n (closedBall w s') ≠ ⊤ :=
      (isCompact_closedBall w s').measure_lt_top.ne
    have hratio1_gt : ratio_bot < (μ_n n).real (ball w s₁) / (Real.pi * s₁ ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      rw [Measure.real]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin_n1).mp hn1
    have hratio2_lt : (μ_n n).real (ball w s') / (Real.pi * s' ^ 2) < ratio_top := by
      have hcb_lt : (μ_n n).real (closedBall w s') < ratio_top * (Real.pi * s' ^ 2) := by
        rw [Measure.real]; exact (ENNReal.lt_ofReal_iff_toReal_lt hfin_n2).mp hn2
      have hle_cb : (μ_n n).real (ball w s') ≤ (μ_n n).real (closedBall w s') :=
        measureReal_mono ball_subset_closedBall hfin_n2
      rw [div_lt_iff₀ (by positivity)]
      linarith
    dsimp only at hmono
    rw [hball_eq s₁ hs₁, hball_eq s' hs'_pos] at hmono
    have hstep1 : ratio_bot < Real.exp (((‖q + r n • w‖ + 1) / 2) * (r n * s₁)) *
        ((μ_n n).real (ball w s₁) / (Real.pi * s₁ ^ 2)) := by
      have hpos_r1 : 0 < (μ_n n).real (ball w s₁) / (Real.pi * s₁ ^ 2) := hratio_bot_pos.trans hratio1_gt
      nlinarith
    have hstep2 : Real.exp (((‖q + r n • w‖ + 1) / 2) * (r n * s')) *
        ((μ_n n).real (ball w s') / (Real.pi * s' ^ 2)) ≤
        Real.exp (((‖q + r n • w‖ + 1) / 2) * (r n * s')) * ratio_top :=
      mul_le_mul_of_nonneg_left hratio2_lt.le (Real.exp_pos _).le
    linarith
  have ht_rhs : Tendsto (fun s' : ℝ ↦ μ.real (ball w s₂) / (Real.pi * s' ^ 2))
      (𝓝[<] s₂) (𝓝 (μ.real (ball w s₂) / (Real.pi * s₂ ^ 2))) := by
    have hs₂_pos : 0 < s₂ := hs₁.trans hs₁₂
    have hden : Tendsto (fun s' : ℝ ↦ Real.pi * s' ^ 2) (𝓝[<] s₂) (𝓝 (Real.pi * s₂ ^ 2)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).const_mul Real.pi
    exact tendsto_const_nhds.div hden (by positivity)
  refine ge_of_tendsto ht_rhs ?_
  filter_upwards [Ioo_mem_nhdsLT hs₁₂] with s' hs'
  refine (hcb_step s' hs').trans ?_
  exact div_le_div_of_nonneg_right
    (measureReal_mono (closedBall_subset_ball hs'.2)
      (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
        (isCompact_closedBall w s₂).measure_lt_top).ne)
    (by positivity [hs₁.trans hs'.1])

/-- Lower ball-mass bound on `C_lim` at any limit `w` of support points `q + r n • w n` of `V n`. -/
private theorem limit_lower_ball_mass_of_moving_support
    {V : ℕ → Measure (SurfaceVarifoldPoint E)} {C_lim : Measure (SurfaceVarifoldPoint E)}
    [∀ n, (V n).Regular] [C_lim.Regular]
    {q u : E} {r : ℕ → ℝ} {R_U : ℝ}
    (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0))
    (hweak : ∀ n, IsWeakStaticSurfaceShrinkerOn (V n) (ball (q + r n • u) (r n * R_U)))
    (hlow : ∀ n, ∀ z ∈ (surfaceVarifoldMass (V n)).support,
      z ∈ ball (q + r n • u) (r n * R_U) →
        ∃ d : ℝ, Real.pi ≤ d ∧
          Tendsto (fun s ↦ (surfaceVarifoldMass (V n)).real (ball z s) / s ^ 2) (𝓝[>] 0) (𝓝 d))
    (hconv : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) (V n)) atTop C_lim)
    {w_seq : ℕ → E} {w : E} (hw_tend : Tendsto w_seq atTop (𝓝 w))
    (hw_supp : ∀ n, q + r n • w_seq n ∈ (surfaceVarifoldMass (V n)).support)
    (hw_in : w ∈ ball u R_U) :
    w ∈ (surfaceVarifoldMass C_lim).support ∧
    ∀ s : ℝ, 0 < s → ball w s ⊆ ball u R_U →
      ENNReal.ofReal (Real.pi * s ^ 2) ≤ surfaceVarifoldMass C_lim (ball w s) := by
  let μ := surfaceVarifoldMass C_lim
  let _ : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass C_lim
  let μ_n (n : ℕ) := surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n))
  let _ : ∀ n, IsFiniteMeasureOnCompacts (μ_n n) :=
    fun n ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) (V n)
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hlt_closed : ∀ s t b : ℝ, 0 < s → s < t → closedBall w t ⊆ ball u R_U →
      0 < b → b < Real.pi * s ^ 2 → ENNReal.ofReal b ≤ μ (closedBall w t) := by
    intro s t b hs hst htU _hb_pos hb_lt
    by_contra hbad
    push Not at hbad
    have hev_up := eventually_measure_compact_lt_of_vague_tendsto hconv.surfaceVarifoldMass
      (isCompact_closedBall w t) hbad
    have ht_exp : Tendsto (fun n ↦ Real.exp (((‖q + r n • w_seq n‖ + 1) / 2) * (r n * s)))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun n ↦ ‖q + r n • w_seq n‖) atTop (𝓝 ‖q‖) := by
        simpa using (tendsto_const_nhds.add (hz.smul hw_tend)).norm
      simpa using (((h1.add_const 1).div_const 2).mul (hz.mul_const s)).rexp
    let δ_w : ℝ := (t - s) / 2
    have hδ_w_pos : 0 < δ_w := by dsimp only [δ_w]; linarith
    have hev_w : ∀ᶠ n in atTop, dist (w_seq n) w < δ_w :=
      hw_tend.eventually (Metric.ball_mem_nhds w hδ_w_pos)
    have hev_exp : ∀ᶠ n in atTop,
        b < Real.pi * s ^ 2 / Real.exp (((‖q + r n • w_seq n‖ + 1) / 2) * (r n * s)) := by
      have hlim : Tendsto (fun n ↦
          Real.pi * s ^ 2 / Real.exp (((‖q + r n • w_seq n‖ + 1) / 2) * (r n * s)))
          atTop (𝓝 (Real.pi * s ^ 2)) := by
        have h := (tendsto_const_nhds (x := Real.pi * s ^ 2)).div ht_exp one_ne_zero
        simpa [Pi.div_def] using h
      exact hlim.eventually (lt_mem_nhds hb_lt)
    have hev_r1 := (by simpa using hz.mul_const (s + δ_w) : Tendsto (fun n ↦ r n * (s + δ_w)) atTop (𝓝 0)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨n, hup, hw_n, hexp_n, hr1⟩ := (hev_up.and (hev_w.and (hev_exp.and hev_r1))).exists
    have hrn : 0 < r n := hr n
    have hwn_in : q + r n • w_seq n ∈ ball (q + r n • u) (r n * R_U) := by
      have hmem_cb : w_seq n ∈ closedBall w t := mem_closedBall.mpr (by dsimp only [δ_w] at hw_n; linarith)
      have hmem_u := mem_ball.mp (htU hmem_cb)
      rw [mem_ball, dist_eq_norm]
      have heq : q + r n • w_seq n - (q + r n • u) = r n • (w_seq n - u) := by
        rw [smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hrn.le]
      exact mul_lt_mul_of_pos_left (by rwa [dist_eq_norm] at hmem_u) hrn
    have hball_sub_n : ball (q + r n • w_seq n) (r n * (s + δ_w)) ⊆
        ball (q + r n • u) (r n * R_U) := by
      intro z hzm
      rw [mem_ball, dist_eq_norm] at hzm
      have hz_cb : w_seq n + (r n)⁻¹ • (z - (q + r n • w_seq n)) ∈ closedBall w t := by
        rw [mem_closedBall, dist_eq_norm]
        have heq : w_seq n + (r n)⁻¹ • (z - (q + r n • w_seq n)) - w =
            (w_seq n - w) + (r n)⁻¹ • (z - (q + r n • w_seq n)) := by abel
        rw [heq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrn.le)]
        have h1 : (r n)⁻¹ * ‖z - (q + r n • w_seq n)‖ < s + δ_w := by
          calc (r n)⁻¹ * ‖z - (q + r n • w_seq n)‖ < (r n)⁻¹ * (r n * (s + δ_w)) :=
                mul_lt_mul_of_pos_left hzm (inv_pos.mpr hrn)
            _ = s + δ_w := by field_simp [hrn.ne']
        have hdw : ‖w_seq n - w‖ < δ_w := by rwa [dist_eq_norm] at hw_n
        dsimp only [δ_w] at h1 hdw; linarith
      have := mem_ball.mp (htU hz_cb)
      rw [mem_ball, dist_eq_norm]
      have heq : z - (q + r n • u) = r n • (w_seq n + (r n)⁻¹ • (z - (q + r n • w_seq n)) - u) := by
        rw [smul_sub, smul_add, smul_inv_smul₀ hrn.ne']; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hrn.le]
      exact mul_lt_mul_of_pos_left (by rwa [dist_eq_norm] at this) hrn
    obtain ⟨d_n, hd_n, hden_n⟩ := hlow n (q + r n • w_seq n) (hw_supp n) hwn_in
    have hden_pi : Tendsto (fun ρ ↦
        (surfaceVarifoldMass (V n)).real (ball (q + r n • w_seq n) ρ) / (Real.pi * ρ ^ 2))
        (𝓝[>] 0) (𝓝 (d_n / Real.pi)) := by
      simpa [div_div, mul_comm] using hden_n.div_const Real.pi
    have hcorr := (hweak n).density_le_corrected_ratio hball_sub_n hr1.le hden_pi
      ⟨mul_pos hrn hs, mul_lt_mul_of_pos_left (by linarith) hrn⟩
    have h1_le : (1 : ℝ) ≤ d_n / Real.pi := (one_le_div Real.pi_pos).mpr hd_n
    have hmass_n : b < (μ_n n).real (ball (w_seq n) s) := by
      have hball_eq : (surfaceVarifoldMass (V n)).real (ball (q + r n • w_seq n) (r n * s)) /
          (Real.pi * (r n * s) ^ 2) = (μ_n n).real (ball (w_seq n) s) / (Real.pi * s ^ 2) := by
        rw [Measure.real, Measure.real,
          surfaceVarifoldMass_parabolicRescale_apply q hrn isOpen_ball.measurableSet,
          preimage_ball_parabolicRescale q (w_seq n) hrn,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
        field_simp [hrn.ne', Real.pi_ne_zero]
      rw [hball_eq] at hcorr
      have hexp_pos : 0 < Real.exp (((‖q + r n • w_seq n‖ + 1) / 2) * (r n * s)) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right (h1_le.trans hcorr) (by positivity : 0 ≤ Real.pi * s ^ 2)
      have hdiv : Real.pi * s ^ 2 / Real.exp (((‖q + r n • w_seq n‖ + 1) / 2) * (r n * s)) ≤
          (μ_n n).real (ball (w_seq n) s) := by
        rw [div_le_iff₀ hexp_pos]
        calc Real.pi * s ^ 2 = 1 * (Real.pi * s ^ 2) := (one_mul _).symm
          _ ≤ Real.exp _ * ((μ_n n).real (ball (w_seq n) s) / (Real.pi * s ^ 2)) * (Real.pi * s ^ 2) := hmul
          _ = (μ_n n).real (ball (w_seq n) s) * Real.exp _ := by field_simp [Real.pi_ne_zero, hs.ne']
      exact hexp_n.trans_le hdiv
    have hsub_cb : ball (w_seq n) s ⊆ closedBall w t := fun z hz' ↦ by
      rw [mem_closedBall]; rw [mem_ball] at hz'
      dsimp only [δ_w] at hw_n
      linarith [dist_triangle z (w_seq n) w]
    have hfin_cb : μ_n n (closedBall w t) ≠ ⊤ := (isCompact_closedBall w t).measure_lt_top.ne
    have hcb_lt : (μ_n n).real (closedBall w t) < b :=
      (ENNReal.lt_ofReal_iff_toReal_lt hfin_cb).mp hup
    linarith [measureReal_mono hsub_cb hfin_cb]
  have hball_low : ∀ s : ℝ, 0 < s → ball w s ⊆ ball u R_U →
      ENNReal.ofReal (Real.pi * s ^ 2) ≤ μ (ball w s) := by
    intro s hs hsubU
    have ht : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.pi * t ^ 2)) (𝓝[<] s)
        (𝓝 (ENNReal.ofReal (Real.pi * s ^ 2))) :=
      ENNReal.tendsto_ofReal (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).const_mul Real.pi)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hs] with t ht_mem
    have ht' : (t + s) / 2 ∈ Ioo t s := ⟨by linarith [ht_mem.2], by linarith [ht_mem.2]⟩
    have hcbU : closedBall w ((t + s) / 2) ⊆ ball u R_U :=
      (closedBall_subset_ball ht'.2).trans hsubU
    have hlim_b : Tendsto ENNReal.ofReal (𝓝[<] (Real.pi * t ^ 2))
        (𝓝 (ENNReal.ofReal (Real.pi * t ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hb_le : ENNReal.ofReal (Real.pi * t ^ 2) ≤ μ (closedBall w ((t + s) / 2)) := by
      refine le_of_tendsto hlim_b ?_
      filter_upwards [Ioo_mem_nhdsLT (show 0 < Real.pi * t ^ 2 by positivity [ht_mem.1])] with b hb
      exact hlt_closed t ((t + s) / 2) b ht_mem.1 ht'.1 hcbU hb.1 hb.2
    exact hb_le.trans (measure_mono (closedBall_subset_ball ht'.2))
  refine ⟨?_, hball_low⟩
  rw [Metric.nhds_basis_ball.mem_measureSupport]
  intro s hs
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp isOpen_ball w hw_in
  let s' := min s δ
  have hs'_pos : 0 < s' := lt_min hs hδ_pos
  have hle := hball_low s' hs'_pos ((ball_subset_ball (min_le_right _ _)).trans hδU)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
    (hle.trans (measure_mono (ball_subset_ball (min_le_left _ _))))

omit [MeasurableSpace E] [BorelSpace E] in
/-- A 2-plane is not contained in a finite union of distinct 2-planes. -/
private theorem exists_mem_plane_notMem_finset
    (P_star : SurfacePlane E) (F₀ : Finset (SurfacePlane E)) (hnot : P_star ∉ F₀) :
    ∃ z : E, P_star.val z = z ∧ ∀ P ∈ F₀, P.val z ≠ z := by
  obtain ⟨L, hL, hLP⟩ := P_star.property
  let b := Module.finBasisOfFinrankEq ℝ L hL
  let e₁ : E := (b 0).val
  let e₂ : E := (b 1).val
  have he₁ : e₁ ∈ L := (b 0).property
  have he₂ : e₂ ∈ L := (b 1).property
  let bad : Set ℝ := ⋃ P ∈ F₀, {t : ℝ | P.val (t • e₁ + e₂) = t • e₁ + e₂}
  have hfin_bad : bad.Finite := by
    refine F₀.finite_toSet.biUnion fun P hP ↦ ?_
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
    by_contra hne
    obtain ⟨K, hK, hKP⟩ := P.property
    have h1 : t₁ • e₁ + e₂ ∈ K := by
      rw [← Submodule.starProjection_eq_self_iff, hKP]; exact ht₁
    have h2 : t₂ • e₁ + e₂ ∈ K := by
      rw [← Submodule.starProjection_eq_self_iff, hKP]; exact ht₂
    have hdiff : (t₁ - t₂) • e₁ ∈ K := by
      have := K.sub_mem h1 h2
      have heq : (t₁ • e₁ + e₂) - (t₂ • e₁ + e₂) = (t₁ - t₂) • e₁ := by
        rw [sub_smul]; abel
      rwa [heq] at this
    have he₁K : e₁ ∈ K := by
      have := K.smul_mem (t₁ - t₂)⁻¹ hdiff
      rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at this
    have he₂K : e₂ ∈ K := by
      have := K.sub_mem h1 (K.smul_mem t₁ he₁K)
      simpa using this
    have hLK : L ≤ K := by
      intro x hx
      have hrep : x = (b.repr ⟨x, hx⟩ 0) • e₁ + (b.repr ⟨x, hx⟩ 1) • e₂ := by
        have := (b.sum_repr ⟨x, hx⟩).symm
        have hval := congrArg Subtype.val this
        rw [Submodule.coe_sum] at hval
        simpa [Fin.sum_univ_two, e₁, e₂] using hval
      rw [hrep]
      exact K.add_mem (K.smul_mem _ he₁K) (K.smul_mem _ he₂K)
    have hEq : L = K := Submodule.eq_of_le_of_finrank_eq hLK (hL.trans hK.symm)
    have hPEq : P = P_star := Subtype.ext (hKP.symm.trans (hEq ▸ hLP))
    exact hnot (hPEq ▸ hP)
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin_bad).nonempty
  refine ⟨t • e₁ + e₂, ?_, fun P hP hmem ↦ ht.2 (mem_iUnion₂.mpr ⟨P, hP, hmem⟩)⟩
  rw [← hLP, Submodule.starProjection_eq_self_iff]
  exact L.add_mem (L.smul_mem t he₁) he₂

end Helpers

/-! ## Section 2: Unconditional Radial-Square Regularity at Concentration Points -/

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 3200000 in
/-- **Unconditional radial-square regularity near isolated concentration points**
(zero hook parameters, arbitrary finite ambient dimension `E`).

Given a blowup atlas `D` and a concentration point `q ∈ Q` isolated in `ball q (2 * r_iso)`,
there exists `r_reg ∈ (0, r_iso)` such that `atlasRadialSq D.atlas q` has nonvanishing
differential everywhere on `ball q (2 * r_reg) \ {q}`. -/
public theorem unconditional_exists_radialSq_regular_radius_at_concentration_point.{uM, uE}
    {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {Q : Set E} {ε : ℝ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {q : E} (hq : q ∈ Q) {r_iso : ℝ} (hr_iso : 0 < r_iso)
    (_hiso_ball : ball q (2 * r_iso) ∩ Q = {q}) :
    ∃ r_reg ∈ Ioo (0 : ℝ) r_iso,
      ∀ y : D.atlas.manifold,
        D.atlas.immersion y ∈ ball q (2 * r_reg) \ {q} →
        letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
        mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0 := by

  classical
  let _ : W.Regular := h.2.1
  let _ : IsFiniteMeasureOnCompacts W := inferInstance
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hW_nu : surfaceVarifoldMass W = ν (-1) := h.2.2.2.1
  have hInt : HasIntegralPlaneTangents W θ := h.2.2.2.2.2.2.1
  have hW_sh : IsWeakStaticSurfaceShrinker W := h.2.2.1
  have hV_orig : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W := hsel.1.2.2.2.2.1
  have hΛ_orig : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ :=
    hsel.1.2.2.2.2.2.2.1
  have hV_diag : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).varifold) atTop W :=
    hV_orig.comp D.strictMono_diag.tendsto_atTop
  have hΛ_diag : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ :=
    hΛ_orig.comp D.strictMono_diag.tendsto_atTop
  have hSmooth_diag : ∀ k, ContMDiff IP 𝓘(ℝ, E) ∞ (S (D.diag k)).position :=
    fun k ↦ (hsel.1.2.2.2.1 (D.diag k)).2.2.2.2.1
  have h3_orig : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target :=
    fun i ↦ (hsel.1.2.2.2.1 i).2.2.2.2.2.1
  have hDef_diag : ∀ R, 0 < R → Tendsto (fun k ↦ (S (D.diag k)).defectEnergy 1 R) atTop (𝓝 0) :=
    fun R hR ↦ (hsel.1.unit_defect R hR).comp D.strictMono_diag.tendsto_atTop
  by_contra hnot
  push Not at hnot
  -- Step 1: Extract a sequence of critical points `y_n` with `x_n → q`, `x_n ≠ q`.
  have hbad : ∀ n : ℕ, ∃ y : D.atlas.manifold,
      D.atlas.immersion y ∈ ball q (2 * min (r_iso / 2) (1 / (2 * ((n : ℝ) + 1)))) \ {q} ∧
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y = 0 := by
    intro n
    have hrn_mem : min (r_iso / 2) (1 / (2 * ((n : ℝ) + 1))) ∈ Ioo (0 : ℝ) r_iso :=
      ⟨lt_min (by linarith) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩
    exact hnot _ hrn_mem
  choose y₀ hy₀_mem hy₀_crit using hbad
  let x₀ (n : ℕ) : E := D.atlas.immersion (y₀ n)
  let r₀ (n : ℕ) : ℝ := ‖x₀ n - q‖
  have hr₀_pos : ∀ n, 0 < r₀ n := fun n ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hy₀_mem n).2)
  have hr₀_zero : Tendsto r₀ atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun n ↦ (hr₀_pos n).le)
      (fun n ↦ ?_) ?_
    · have hb := mem_ball.mp (hy₀_mem n).1
      rw [dist_eq_norm] at hb
      have hle : 2 * min (r_iso / 2) (1 / (2 * ((n : ℝ) + 1))) ≤ 1 / ((n : ℝ) + 1) := by
        have := min_le_right (r_iso / 2) (1 / (2 * ((n : ℝ) + 1)))
        have heq : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by field_simp
        linarith
      exact hb.le.trans hle
    · simpa [Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  -- Step 2: Subsequence with unit directions `u_n → u_∞ ∈ sphere 0 1`.
  let u₀ (n : ℕ) : E := (r₀ n)⁻¹ • (x₀ n - q)
  have hu₀_mem : ∀ n, u₀ n ∈ sphere (0 : E) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₀_pos n).le),
      inv_mul_cancel₀ (hr₀_pos n).ne']
  obtain ⟨u_inf, hu_inf_sph, φ₁, hφ₁, hφ₁_u⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu₀_mem
  have hu_inf_norm : ‖u_inf‖ = 1 := mem_sphere_zero_iff_norm.mp hu_inf_sph
  -- Step 3: Blow up `W` around `q` along `r₀ ∘ φ₁` to get an integral plane sum `C_W`.
  have hq_supp : q ∈ (surfaceVarifoldMass W).support := by
    rw [hW_nu]; exact hQ.2.2.1 hq
  obtain ⟨φ₂, C_W, hφ₂, hCW_reg, _hCW_ne, hCW_conv, hCW_sum⟩ :=
    exists_integral_spatial_tangent_of_blowup S h3_orig hV_orig hΛ_orig hW_sh hInt hq_supp
      (r₀ ∘ φ₁) (fun n ↦ hr₀_pos (φ₁ n)) (hr₀_zero.comp hφ₁.tendsto_atTop)
  let φ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let y (n : ℕ) := y₀ (φ n)
  let x (n : ℕ) := x₀ (φ n)
  let r (n : ℕ) := r₀ (φ n)
  let u (n : ℕ) := u₀ (φ n)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ hr₀_pos (φ n)
  have hr_zero : Tendsto r atTop (𝓝 0) := hr₀_zero.comp hφ.tendsto_atTop
  have hu_tend : Tendsto u atTop (𝓝 u_inf) := hφ₁_u.comp hφ₂.tendsto_atTop
  have hu_norm : ∀ n, ‖u n‖ = 1 := fun n ↦ mem_sphere_zero_iff_norm.mp (hu₀_mem (φ n))
  -- Step 4: Show `u_inf ∈ (surfaceVarifoldMass C_W).support` and get macro ball masses on `C_W`.
  let _ : C_W.Regular := hCW_reg
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass C_W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass C_W
  let _ (n : ℕ) : IsFiniteMeasureOnCompacts
      (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)) := by
    let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr_pos n) W
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hu_supp : u_inf ∈ (surfaceVarifoldMass C_W).support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨s, hs_pos, hs_sub⟩ := Metric.mem_nhds_iff.mp hU
    let s₁ : ℝ := min s (1 / 2) / 2
    have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; positivity
    have hs₁_lt_s : s₁ < s := by
      dsimp only [s₁]
      have : min s (1 / 2) ≤ s := min_le_left _ _
      linarith
    have hs₁_le : s₁ ≤ 1 / 4 := by
      dsimp only [s₁]
      have : min s (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith
    have hlow_ev : ∀ᶠ n in atTop,
        ENNReal.ofReal ((Real.pi / 4) * (s₁ / 2) ^ 2) ≤
          surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)
            (closedBall u_inf s₁) := by
      have hdist_ev := hu_tend.eventually (Metric.ball_mem_nhds u_inf (half_pos hs₁_pos))
      have hr_ev := hr_zero.eventually (gt_mem_nhds (show 0 < min 1 (2 / ((‖q‖ + 2) * s₁)) by
        positivity))
      filter_upwards [hdist_ev, hr_ev] with n hdn hrn
      have hrn_lt1 : r n < 1 := lt_of_lt_of_le hrn (min_le_left _ _)
      have hrn_lt2 : r n < 2 / ((‖q‖ + 2) * s₁) := lt_of_lt_of_le hrn (min_le_right _ _)
      have hx_supp : x n ∈ (surfaceVarifoldMass W).support := by
        rw [hW_nu]
        have hx_in : x n ∈ (ν (-1)).support \ Q := by
          rw [← D.range_eq]; exact ⟨y n, rfl⟩
        exact hx_in.1
      obtain ⟨⟨m_x, hm_x_pos, hθx⟩, hden_x, _⟩ := hInt (x n) hx_supp
      have hball_sub : ball (x n) (r n * (s₁ / 2)) ⊆ closedBall (q + r n • u_inf) (r n * s₁) := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_closedBall, dist_eq_norm]
        have hxn_eq : x n - (q + r n • u_inf) = r n • (u n - u_inf) := by
          dsimp only [u, u₀]
          rw [smul_sub, smul_inv_smul₀ (hr_pos n).ne']; abel
        calc ‖z - (q + r n • u_inf)‖
            = ‖(z - x n) + (x n - (q + r n • u_inf))‖ := by congr 1; abel
          _ ≤ ‖z - x n‖ + ‖x n - (q + r n • u_inf)‖ := norm_add_le _ _
          _ ≤ r n * (s₁ / 2) + r n * ‖u n - u_inf‖ := by
              gcongr; rw [hxn_eq, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
          _ ≤ r n * (s₁ / 2) + r n * (s₁ / 2) := by
              gcongr; have := (mem_ball.mp hdn).le; rwa [dist_eq_norm] at this
          _ = r n * s₁ := by ring
      have hrad_lt1 : r n * (s₁ / 2) < 1 := by nlinarith [hr_pos n, hs₁_pos, hs₁_le, hrn_lt1]
      have hlim_low : Tendsto (fun t : ℝ ↦
          Real.exp (((‖x n‖ + 1) / 2) * t) *
            ((surfaceVarifoldMass W).real (ball (x n) t) / (Real.pi * t ^ 2)))
          (𝓝[>] 0) (𝓝 (θ (x n))) := by
        have h1 : Tendsto (fun t : ℝ ↦ Real.exp (((‖x n‖ + 1) / 2) * t)) (𝓝[>] 0) (𝓝 1) := by
          have hc : Continuous (fun t : ℝ ↦ Real.exp (((‖x n‖ + 1) / 2) * t)) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1.mul hden_x
      have hge_rat : θ (x n) ≤
          Real.exp (((‖x n‖ + 1) / 2) * (r n * (s₁ / 2))) *
            ((surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) /
              (Real.pi * (r n * (s₁ / 2)) ^ 2)) := by
        have hev_t := Ioo_mem_nhdsGT (mul_pos (hr_pos n) (half_pos hs₁_pos))
        have hle_ev : ∀ᶠ t in 𝓝[>] 0,
            Real.exp (((‖x n‖ + 1) / 2) * t) *
              ((surfaceVarifoldMass W).real (ball (x n) t) / (Real.pi * t ^ 2)) ≤
            Real.exp (((‖x n‖ + 1) / 2) * (r n * (s₁ / 2))) *
              ((surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) /
                (Real.pi * (r n * (s₁ / 2)) ^ 2)) := by
          filter_upwards [hev_t] with t ht
          exact hW_sh.corrected_ratio_mono (x n) ⟨ht.1, ht.2.trans hrad_lt1⟩
            ⟨mul_pos (hr_pos n) (half_pos hs₁_pos), hrad_lt1⟩ ht.2.le
        exact le_of_tendsto hlim_low hle_ev
      have hθ_ge : (1 : ℝ) ≤ θ (x n) := by rw [hθx]; exact_mod_cast hm_x_pos
      have hexp_le : Real.exp (((‖x n‖ + 1) / 2) * (r n * (s₁ / 2))) ≤ 4 := by
        have hxn_le : ‖x n‖ ≤ ‖q‖ + r n := by
          have := norm_add_le q (x n - q)
          simpa [r, r₀, x, x₀] using this
        have harg_le : ((‖x n‖ + 1) / 2) * (r n * (s₁ / 2)) ≤ 1 := by
          have h1 : r n * (s₁ / 2) ≤ 1 / (‖q‖ + 2) := by
            have := mul_lt_mul_of_pos_right hrn_lt2 (half_pos hs₁_pos)
            have hsimp : 2 / ((‖q‖ + 2) * s₁) * (s₁ / 2) = 1 / (‖q‖ + 2) := by field_simp
            linarith
          have h2 : (‖x n‖ + 1) / 2 ≤ ‖q‖ + 2 := by linarith [hrn_lt1, norm_nonneg q]
          have h4 : (‖x n‖ + 1) / 2 * (r n * (s₁ / 2)) ≤
              (‖q‖ + 2) * (1 / (‖q‖ + 2)) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
          have h5 : (‖q‖ + 2) * (1 / (‖q‖ + 2)) = 1 := by field_simp
          linarith
        exact (Real.exp_le_exp.mpr harg_le).trans (by
          have := Real.exp_one_lt_d9; linarith)
      have hreal_lb : (Real.pi / 4) * (r n * (s₁ / 2)) ^ 2 ≤
          (surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) := by
        have hpos_d : 0 < Real.pi * (r n * (s₁ / 2)) ^ 2 :=
          mul_pos Real.pi_pos (sq_pos_of_pos (mul_pos (hr_pos n) (half_pos hs₁_pos)))
        have h1 : 1 ≤ 4 * ((surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) /
            (Real.pi * (r n * (s₁ / 2)) ^ 2)) := by
          calc (1 : ℝ) ≤ θ (x n) := hθ_ge
            _ ≤ _ := hge_rat
            _ ≤ _ := mul_le_mul_of_nonneg_right hexp_le (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hpos_d.le
        have h3 : 4 * ((surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) /
            (Real.pi * (r n * (s₁ / 2)) ^ 2)) * (Real.pi * (r n * (s₁ / 2)) ^ 2) =
            4 * (surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) := by
          rw [mul_assoc, div_mul_cancel₀ _ hpos_d.ne']
        linarith
      have hfin_W : surfaceVarifoldMass W (ball (x n) (r n * (s₁ / 2))) ≠ ⊤ :=
        ((isFiniteMeasureOnCompacts_surfaceVarifoldMass W).lt_top_of_isCompact
          (isCompact_closedBall (x n) (r n * (s₁ / 2)))).trans_le'
          (measure_mono ball_subset_closedBall) |>.ne
      rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_closedBall q u_inf (hr_pos n)]
      have hmul_eq : (r n)⁻¹ ^ 2 * ((Real.pi / 4) * (r n * (s₁ / 2)) ^ 2) =
          (Real.pi / 4) * (s₁ / 2) ^ 2 := by field_simp [(hr_pos n).ne']
      calc ENNReal.ofReal ((Real.pi / 4) * (s₁ / 2) ^ 2)
          = ENNReal.ofReal ((r n)⁻¹ ^ 2) *
              ENNReal.ofReal ((Real.pi / 4) * (r n * (s₁ / 2)) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), hmul_eq]
        _ ≤ ENNReal.ofReal ((r n)⁻¹ ^ 2) *
              surfaceVarifoldMass W (ball (x n) (r n * (s₁ / 2))) := by
            gcongr
            rw [← ENNReal.ofReal_toReal hfin_W]
            exact ENNReal.ofReal_le_ofReal hreal_lb
        _ ≤ ENNReal.ofReal ((r n)⁻¹ ^ 2) *
              surfaceVarifoldMass W (closedBall (q + r n • u_inf) (r n * s₁)) := by
            gcongr
    have hge_CW : ENNReal.ofReal ((Real.pi / 4) * (s₁ / 2) ^ 2) ≤
        surfaceVarifoldMass C_W (closedBall u_inf s₁) := by
      have hCW_m_surf : VagueMeasureTendsto
          (fun n ↦ surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)) atTop
          (surfaceVarifoldMass C_W) := hCW_conv.surfaceVarifoldMass
      exact measure_compact_ge_of_vague_tendsto_frequently hCW_m_surf
        (isCompact_closedBall u_inf s₁) hlow_ev.frequently
    have hpos_m : 0 < surfaceVarifoldMass C_W (closedBall u_inf s₁) :=
      (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hge_CW
    have hsub_U : closedBall u_inf s₁ ⊆ U := fun z hz ↦
      hs_sub (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) hs₁_lt_s))
    exact hpos_m.trans_le (measure_mono hsub_U)
  -- Step 5: Macro ball masses of `C_W` at `u_inf`.
  obtain ⟨F_pl, n_Q, _, hCW_eq, _⟩ := hCW_sum
  have hball_mass := exists_ball_mass_of_plane_sum_inter (F := F_pl) (n_Q := n_Q) (x₀ := u_inf)
  obtain ⟨a₀, ha₀, ha₀_mass⟩ := hball_mass
  let F₀ := F_pl.filter (fun P ↦ P.val u_inf = u_inf)
  let m_u := ∑ P ∈ F₀, n_Q P
  have hm_u_pos : 0 < m_u := by
    by_contra h0
    have hm0 : m_u = 0 := Nat.eq_zero_of_not_pos h0
    have hzero := ha₀_mass a₀ ⟨ha₀.1, by linarith [ha₀.1]⟩
    change surfaceVarifoldMass (∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea) (ball u_inf a₀) =
      ENNReal.ofReal ((m_u : ℝ) * Real.pi * a₀ ^ 2) at hzero
    rw [← hCW_eq, hm0] at hzero
    simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at hzero
    have hpos := (Measure.mem_support_iff_forall u_inf).mp hu_supp (ball u_inf a₀)
      (Metric.ball_mem_nhds u_inf ha₀.1)
    exact hpos.ne' hzero
  -- Step 6: Macro parameters and eventually applying `exists_macro_unit_components_weak`.
  let η_H : ℝ := min ((1 / 8192 : ℝ) ^ 3 / 128) (1 / (2 * ((m_u : ℝ) + 1)))
  have hη_pos : 0 < η_H := lt_min (by positivity) (by positivity)
  have hη_H_bound : η_H ≤ (1 / 8192 : ℝ) ^ 3 / 128 := min_le_left _ _
  have hη_le : η_H ≤ 1 := hη_H_bound.trans (by norm_num)
  have hη_small : (m_u : ℝ) * η_H < 1 := by
    have h1 : η_H ≤ 1 / (2 * ((m_u : ℝ) + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < (m_u : ℝ) + 1 := by positivity
    have h2 : (m_u : ℝ) * η_H ≤ (m_u : ℝ) / (2 * ((m_u : ℝ) + 1)) := by
      calc (m_u : ℝ) * η_H ≤ (m_u : ℝ) * (1 / (2 * ((m_u : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m_u)
        _ = (m_u : ℝ) / (2 * ((m_u : ℝ) + 1)) := by ring
    have h3 : (m_u : ℝ) / (2 * ((m_u : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    exact h2.trans_lt h3
  obtain ⟨δ_sl, δ_in, ε_thr, hδ_sl, hδ_in, hε_pos, hε_cut, hε_sl, hε_in, hlo, hhi, hinner⟩ :=
    exists_macro_thresholds m_u hη_pos
  have hΛ_fin : Λ (ball q r_iso) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall q r_iso).measure_lt_top).ne
  have hΛ_zero := tendsto_measure_punctured_ball_zero hr_iso hΛ_fin hr_pos hr_zero
  let p (n : ℕ) : E := q + r n • u_inf
  let a (n : ℕ) : ℝ := a₀ * r n
  have hCW_m : VagueMeasureTendsto
      (fun n ↦ surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)) atTop
      (surfaceVarifoldMass C_W) := hCW_conv.surfaceVarifoldMass
  have hev_curv : ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      (S (D.diag k)).curvatureEnergyMeasure (closedBall (p n) (2 * a n)) <
        ENNReal.ofReal ε_thr := by
    let _ (k : ℕ) : IsFiniteMeasureOnCompacts (S (D.diag k)).curvatureEnergyMeasure :=
      (S (D.diag k)).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
    filter_upwards [hΛ_zero.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε_pos))] with n hn
    have hsub : closedBall (p n) (2 * a n) ⊆ ball q (2 * r n) \ {q} := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 : ‖z - q‖ ≤ r n * (1 + 2 * a₀) := by
        calc ‖z - q‖ = ‖(z - p n) + r n • u_inf‖ := by dsimp only [p]; congr 1; abel
          _ ≤ ‖z - p n‖ + ‖r n • u_inf‖ := norm_add_le _ _
          _ ≤ 2 * a n + r n * 1 := by
              gcongr; rw [norm_smul, Real.norm_of_nonneg (hr_pos n).le, hu_inf_norm]
          _ = r n * (1 + 2 * a₀) := by dsimp only [a]; ring
      have h2 : 0 < ‖z - q‖ := by
        have h3 : r n * (1 - 2 * a₀) ≤ ‖z - q‖ := by
          have := norm_sub_norm_le (r n • u_inf) (p n - z)
          have heq : r n • u_inf - (p n - z) = z - q := by dsimp only [p]; abel
          rw [heq, norm_smul, Real.norm_of_nonneg (hr_pos n).le, hu_inf_norm, mul_one,
            norm_sub_rev] at this
          linarith [show 2 * a n = 2 * a₀ * r n by dsimp only [a]; ring]
        nlinarith [hr_pos n, ha₀.2]
      exact ⟨mem_ball.mpr (by rw [dist_eq_norm]; nlinarith [hr_pos n, ha₀.2]),
        sub_ne_zero.mp (norm_pos_iff.mp h2)⟩
    have hΛ_lt : Λ (closedBall (p n) (2 * a n)) < ENNReal.ofReal ε_thr :=
      (measure_mono hsub).trans_lt hn
    exact eventually_measure_compact_lt_of_vague_tendsto hΛ_diag
      (isCompact_closedBall (p n) (2 * a n)) hΛ_lt
  have ha₀_pos : 0 < a₀ := ha₀.1
  have hm_u_rpos : (0 : ℝ) < (m_u : ℝ) := by exact_mod_cast hm_u_pos
  have hev_U : ∀ᶠ n in atTop,
      surfaceVarifoldMass W (closedBall (p n) (2 * a n)) <
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * (a n) ^ 2) := by
    let δU : ℝ := min (a₀ / 2) (a₀ / (16 * ((m_u : ℝ) + 1)))
    have hδU_pos : 0 < δU := lt_min (by positivity) (by positivity)
    have hlt_CW : surfaceVarifoldMass C_W (closedBall u_inf (2 * a₀)) <
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2) := by
      have hsub_u : closedBall u_inf (2 * a₀) ⊆ ball u_inf (2 * a₀ + δU) :=
        closedBall_subset_ball (by linarith)
      have hmass_u := ha₀_mass (2 * a₀ + δU)
        ⟨by positivity, by linarith [min_le_left (a₀ / 2) (a₀ / (16 * ((m_u : ℝ) + 1)))]⟩
      change surfaceVarifoldMass (∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea)
        (ball u_inf (2 * a₀ + δU)) =
        ENNReal.ofReal ((m_u : ℝ) * Real.pi * (2 * a₀ + δU) ^ 2) at hmass_u
      calc surfaceVarifoldMass C_W (closedBall u_inf (2 * a₀))
          ≤ surfaceVarifoldMass C_W (ball u_inf (2 * a₀ + δU)) := measure_mono hsub_u
        _ = ENNReal.ofReal ((m_u : ℝ) * Real.pi * (2 * a₀ + δU) ^ 2) := by
            rw [hCW_eq]; exact hmass_u
        _ < ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2) := by
            apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
            have h1 : δU ≤ a₀ / 2 := min_le_left _ _
            have h2 : δU ≤ a₀ / (16 * ((m_u : ℝ) + 1)) := min_le_right _ _
            have hsq : (2 * a₀ + δU) ^ 2 - 4 * a₀ ^ 2 ≤ 5 * a₀ * δU := by nlinarith
            have h3 : (m_u : ℝ) * (5 * a₀ * δU) < (1 / 2) * a₀ ^ 2 := by
              have h4 : (m_u : ℝ) * (5 * a₀ * (a₀ / (16 * ((m_u : ℝ) + 1)))) =
                  (5 * (m_u : ℝ) / (16 * ((m_u : ℝ) + 1))) * a₀ ^ 2 := by field_simp
              have h5 : 5 * (m_u : ℝ) / (16 * ((m_u : ℝ) + 1)) < 1 / 2 := by
                rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
              calc (m_u : ℝ) * (5 * a₀ * δU)
                  ≤ (m_u : ℝ) * (5 * a₀ * (a₀ / (16 * ((m_u : ℝ) + 1)))) := by gcongr
                _ = (5 * (m_u : ℝ) / (16 * ((m_u : ℝ) + 1))) * a₀ ^ 2 := h4
                _ < (1 / 2) * a₀ ^ 2 := mul_lt_mul_of_pos_right h5 (sq_pos_of_pos ha₀_pos)
            have h4 : (m_u : ℝ) * (2 * a₀ + δU) ^ 2 < (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2 := by
              nlinarith [hsq, h3]
            calc (m_u : ℝ) * Real.pi * (2 * a₀ + δU) ^ 2
                = Real.pi * ((m_u : ℝ) * (2 * a₀ + δU) ^ 2) := by ring
              _ < Real.pi * ((4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2) :=
                  mul_lt_mul_of_pos_left h4 Real.pi_pos
              _ = Real.pi * (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2 := by ring
    filter_upwards [eventually_measure_compact_lt_of_vague_tendsto hCW_m
      (isCompact_closedBall u_inf (2 * a₀)) hlt_CW] with n hn
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_closedBall q u_inf (hr_pos n)] at hn
    have hmul := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr_pos n))).ne'
      ENNReal.ofReal_ne_top hn
    have hlhs : ENNReal.ofReal ((r n) ^ 2) * (ENNReal.ofReal ((r n)⁻¹ ^ 2) *
        surfaceVarifoldMass W (closedBall (q + r n • u_inf) (r n * (2 * a₀)))) =
        surfaceVarifoldMass W (closedBall (p n) (2 * a n)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (r n) ^ 2 * (r n)⁻¹ ^ 2 = 1 := by field_simp [(hr_pos n).ne']
      rw [h1, ENNReal.ofReal_one, one_mul]
      congr 2; dsimp only [a]; ring
    have hrhs : ENNReal.ofReal ((r n) ^ 2) *
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2) =
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * (a n) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [a]; ring
    rwa [hlhs, hrhs] at hmul
  have hev_a : ∀ᶠ n in atTop,
      surfaceVarifoldMass W (closedBall (p n) (a n)) <
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * (a n) ^ 2) := by
    let δr := min (a₀ / 2) (a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)))
    have hδsl_pos : 0 < δ_sl := hδ_sl.1
    have hδr_pos : 0 < δr := lt_min (by positivity) (by positivity)
    have hlt_CW : surfaceVarifoldMass C_W (closedBall u_inf a₀) <
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * a₀ ^ 2) := by
      have hmass_a := ha₀_mass (a₀ + δr)
        ⟨by positivity, by linarith [min_le_left (a₀ / 2) (a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)))]⟩
      change surfaceVarifoldMass (∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea)
        (ball u_inf (a₀ + δr)) =
        ENNReal.ofReal ((m_u : ℝ) * Real.pi * (a₀ + δr) ^ 2) at hmass_a
      calc surfaceVarifoldMass C_W (closedBall u_inf a₀)
          ≤ surfaceVarifoldMass C_W (ball u_inf (a₀ + δr)) :=
            measure_mono (closedBall_subset_ball (by linarith))
        _ = ENNReal.ofReal ((m_u : ℝ) * Real.pi * (a₀ + δr) ^ 2) := by
            rw [hCW_eq]; exact hmass_a
        _ < ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * a₀ ^ 2) := by
            apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
            have h1 : δr ≤ a₀ / 2 := min_le_left _ _
            have h2 : δr ≤ a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)) := min_le_right _ _
            have hsq : (a₀ + δr) ^ 2 - a₀ ^ 2 ≤ 3 * a₀ * δr := by nlinarith
            have h3 : (m_u : ℝ) * Real.pi * (3 * a₀ * δr) < δ_sl * a₀ ^ 2 := by
              have h4 : (m_u : ℝ) * Real.pi * (3 * a₀ *
                  (a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)))) =
                  (3 * (m_u : ℝ) / (8 * ((m_u : ℝ) + 1))) * (δ_sl * a₀ ^ 2) := by field_simp
              have h5 : 3 * (m_u : ℝ) / (8 * ((m_u : ℝ) + 1)) < 1 := by
                rw [div_lt_one (by positivity)]; linarith
              calc (m_u : ℝ) * Real.pi * (3 * a₀ * δr)
                  ≤ (m_u : ℝ) * Real.pi * (3 * a₀ *
                      (a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)))) := by gcongr
                _ = (3 * (m_u : ℝ) / (8 * ((m_u : ℝ) + 1))) * (δ_sl * a₀ ^ 2) := h4
                _ < 1 * (δ_sl * a₀ ^ 2) :=
                    mul_lt_mul_of_pos_right h5 (mul_pos hδsl_pos (sq_pos_of_pos ha₀_pos))
                _ = δ_sl * a₀ ^ 2 := one_mul _
            have hpi_mul : (m_u : ℝ) * Real.pi * ((a₀ + δr) ^ 2 - a₀ ^ 2) ≤
                (m_u : ℝ) * Real.pi * (3 * a₀ * δr) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            linarith
    filter_upwards [eventually_measure_compact_lt_of_vague_tendsto hCW_m
      (isCompact_closedBall u_inf a₀) hlt_CW] with n hn
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_closedBall q u_inf (hr_pos n)] at hn
    have hmul := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr_pos n))).ne'
      ENNReal.ofReal_ne_top hn
    have hlhs : ENNReal.ofReal ((r n) ^ 2) * (ENNReal.ofReal ((r n)⁻¹ ^ 2) *
        surfaceVarifoldMass W (closedBall (q + r n • u_inf) (r n * a₀))) =
        surfaceVarifoldMass W (closedBall (p n) (a n)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (r n) ^ 2 * (r n)⁻¹ ^ 2 = 1 := by field_simp [(hr_pos n).ne']
      rw [h1, ENNReal.ofReal_one, one_mul]
      congr 2; dsimp only [a]; ring
    have hrhs : ENNReal.ofReal ((r n) ^ 2) *
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * a₀ ^ 2) =
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * (a n) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [a]; ring
    rwa [hlhs, hrhs] at hmul
  have hev_sl : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a n * δ_sl) ^ 2) <
        surfaceVarifoldMass W (ball (p n) (a n * δ_sl)) := by
    have hδsl_pos : 0 < δ_sl := hδ_sl.1
    have hgt_CW : ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a₀ * δ_sl) ^ 2) <
        surfaceVarifoldMass C_W (ball u_inf (a₀ * δ_sl)) := by
      have hmass_sl := ha₀_mass (a₀ * δ_sl)
        ⟨mul_pos ha₀_pos hδsl_pos, by nlinarith [ha₀_pos, hδ_sl.2]⟩
      change surfaceVarifoldMass (∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea)
        (ball u_inf (a₀ * δ_sl)) =
        ENNReal.ofReal ((m_u : ℝ) * Real.pi * (a₀ * δ_sl) ^ 2) at hmass_sl
      rw [hCW_eq, hmass_sl]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      nlinarith [Real.pi_pos, sq_pos_of_pos (mul_pos ha₀_pos hδsl_pos)]
    filter_upwards [eventually_measure_open_gt_of_vague_tendsto' hCW_m isOpen_ball hgt_CW]
      with n hn
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball q u_inf (hr_pos n)] at hn
    have hmul := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr_pos n))).ne'
      ENNReal.ofReal_ne_top hn
    have hlhs : ENNReal.ofReal ((r n) ^ 2) *
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a₀ * δ_sl) ^ 2) =
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a n * δ_sl) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [a]; ring
    have hrhs : ENNReal.ofReal ((r n) ^ 2) * (ENNReal.ofReal ((r n)⁻¹ ^ 2) *
        surfaceVarifoldMass W (ball (q + r n • u_inf) (r n * (a₀ * δ_sl)))) =
        surfaceVarifoldMass W (ball (p n) (a n * δ_sl)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (r n) ^ 2 * (r n)⁻¹ ^ 2 = 1 := by field_simp [(hr_pos n).ne']
      rw [h1, ENNReal.ofReal_one, one_mul]
      congr 2; dsimp only [a]; ring
    rwa [hlhs, hrhs] at hmul
  have hev_pt : ∀ k : Fin (64 * (m_u + 1) + 1), ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) *
          (a n * (1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ))) ^ 2) <
        surfaceVarifoldMass W (ball (p n) (a n * (1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ)))) := by
    intro k
    let pt_k : ℝ := 1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ)
    have hpt_pos : 0 < pt_k := by dsimp only [pt_k]; positivity
    have hpt_le2 : pt_k ≤ 2 := by
      dsimp only [pt_k]
      have hk : (k : ℝ) ≤ ((64 * (m_u + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have : (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk
      linarith
    have hgt_CW : ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a₀ * pt_k) ^ 2) <
        surfaceVarifoldMass C_W (ball u_inf (a₀ * pt_k)) := by
      rw [hCW_eq, ha₀_mass (a₀ * pt_k) ⟨mul_pos ha₀.1 hpt_pos, by nlinarith [ha₀.1]⟩]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      nlinarith [Real.pi_pos, sq_pos_of_pos (mul_pos ha₀.1 hpt_pos)]
    filter_upwards [eventually_measure_open_gt_of_vague_tendsto' hCW_m isOpen_ball hgt_CW]
      with n hn
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball q u_inf (hr_pos n)] at hn
    have hmul := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr_pos n))).ne'
      ENNReal.ofReal_ne_top hn
    have hlhs : ENNReal.ofReal ((r n) ^ 2) *
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a₀ * pt_k) ^ 2) =
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a n * pt_k) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [a]; ring
    have hrhs : ENNReal.ofReal ((r n) ^ 2) * (ENNReal.ofReal ((r n)⁻¹ ^ 2) *
        surfaceVarifoldMass W (ball (q + r n • u_inf) (r n * (a₀ * pt_k)))) =
        surfaceVarifoldMass W (ball (p n) (a n * pt_k)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (r n) ^ 2 * (r n)⁻¹ ^ 2 = 1 := by field_simp [(hr_pos n).ne']
      rw [h1, ENNReal.ofReal_one, one_mul]
      congr 2; dsimp only [a]; ring
    rwa [hlhs, hrhs] at hmul
  have hev_all : ∀ᶠ n in atTop,
      (∀ᶠ k in atTop, (S (D.diag k)).curvatureEnergyMeasure (closedBall (p n) (2 * a n)) <
        ENNReal.ofReal ε_thr) ∧
      surfaceVarifoldMass W (closedBall (p n) (2 * a n)) <
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * (a n) ^ 2) ∧
      surfaceVarifoldMass W (closedBall (p n) (a n)) <
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * (a n) ^ 2) ∧
      ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a n * δ_sl) ^ 2) <
        surfaceVarifoldMass W (ball (p n) (a n * δ_sl)) ∧
      (∀ k : Fin (64 * (m_u + 1) + 1),
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) *
            (a n * (1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ))) ^ 2) <
          surfaceVarifoldMass W (ball (p n) (a n * (1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ))))) ∧
      x n ∈ ball (p n) (a n * δ_in / 4) := by
    have hev_x_in : ∀ᶠ n in atTop, x n ∈ ball (p n) (a n * δ_in / 4) := by
      have hδin_pos : 0 < δ_in := hδ_in.1
      filter_upwards [hu_tend.eventually (Metric.ball_mem_nhds u_inf
        (show 0 < a₀ * δ_in / 4 by positivity))] with n hn
      rw [dist_eq_norm] at hn
      rw [mem_ball, dist_eq_norm]
      have hxn_eq : x n - p n = r n • (u n - u_inf) := by
        dsimp only [p, u, u₀]; rw [smul_sub, smul_inv_smul₀ (hr_pos n).ne']; abel
      rw [hxn_eq, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
      calc r n * ‖u n - u_inf‖ < r n * (a₀ * δ_in / 4) :=
            mul_lt_mul_of_pos_left hn (hr_pos n)
        _ = a n * δ_in / 4 := by dsimp only [a]; ring
    filter_upwards [hev_curv, hev_U, hev_a, hev_sl, eventually_all.mpr hev_pt, hev_x_in]
      with n h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨N₀, hN₀⟩ := hev_all.exists_forall_of_atTop
  -- Step 7: Apply `exists_macro_unit_components_weak` + finite closed cover on `D.atlas.G`.
  have hW_den_all : ∀ z ∈ (surfaceVarifoldMass W).support,
      ∃ d_z : ℝ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d_z) := fun z hz ↦
    let ⟨_, hdz, _⟩ := hInt z hz
    ⟨θ z, hdz⟩
  have hcomp : ∀ n : ℕ, ∃ (V : Fin m_u → Measure (SurfaceVarifoldPoint E)),
      IsLocalComponentSum W V (ball (p (N₀ + n)) (a (N₀ + n) * δ_in)) ∧
      (∀ l, IsWeakStaticSurfaceShrinkerOn (V l) (ball (p (N₀ + n)) (a (N₀ + n) * δ_in))) ∧
      (∀ l, ∀ z ∈ closedBall (p (N₀ + n)) (a (N₀ + n) * δ_in),
        ∀ s ∈ Ioc (0 : ℝ) (a (N₀ + n) * δ_in),
          (surfaceVarifoldMass (V l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2) ∧
      ∀ l, ∀ z ∈ (surfaceVarifoldMass (V l)).support,
        z ∈ ball (p (N₀ + n)) (a (N₀ + n) * δ_in) →
          ∃ d_l : ℝ, Real.pi ≤ d_l ∧
            Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball z s) / s ^ 2)
              (𝓝[>] 0) (𝓝 d_l) := by
    intro n
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := hN₀ (N₀ + n) (Nat.le_add_right N₀ n)
    exact exists_macro_unit_components_weak (X := fun k ↦ S (D.diag k)) (W := W)
      (mul_pos ha₀.1 (hr_pos (N₀ + n))) hm_u_pos hη_pos hη_le hδ_sl hδ_in hε_cut hε_sl hε_in
      hlo hhi hinner hSmooth_diag hV_diag hDef_diag h1 h2 h3 h4 h5
      (fun z hz _ ↦ hW_den_all z hz)
  choose V_arr hV_sum hV_weak hV_up hV_low using hcomp
  -- Pick a sheet label `l n` and nearby interior point `a' n` for each `n`.
  have hpick : ∀ n : ℕ, ∃ (l : Fin m_u) (x' : E) (L_tan : Submodule ℝ E),
      Module.finrank ℝ L_tan = 2 ∧
      x' ∈ (surfaceVarifoldMass (V_arr n l)).support ∧
      x' ∈ ball (p (N₀ + n)) (a (N₀ + n) * δ_in / 2) ∧
      ‖x' - x (N₀ + n)‖ < r (N₀ + n) * (1 / ((n : ℝ) + 1)) ∧
      ‖L_tan.starProjection (u (N₀ + n))‖ < 1 / 16 ∧
      ∀ v ∈ L_tan, ∃ (xs : ℕ → E) (ts : ℕ → ℝ),
        (∀ j, xs j ∈ (surfaceVarifoldMass (V_arr n l)).support) ∧ (∀ j, 0 < ts j) ∧
        Tendsto ts atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (ts j)⁻¹ • (xs j - x')) atTop (𝓝 v) := by
    intro n
    let k_n := N₀ + n
    let y_n := y k_n
    let j_n := D.atlas.chosenIdx y_n
    let a_n : Plane := D.atlas.sheetChart j_n y_n
    have hy_src : y_n ∈ (D.atlas.sheetChart j_n).source := by
      let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      have hsrc := mem_chart_source ℂ y_n
      change y_n ∈ ((D.atlas.sheetChart j_n).trans
        complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).source at hsrc
      rw [OpenPartialHomeomorph.trans_source] at hsrc
      exact hsrc.1
    have ha_n_V : a_n ∈ D.atlas.V j_n := by
      have := (D.atlas.sheetChart j_n).map_source hy_src
      rwa [D.atlas.sheetChart_target] at this
    have hGa_n : D.atlas.G j_n a_n = x k_n := by
      have hsymm : (D.atlas.sheetChart j_n).symm a_n = y_n :=
        (D.atlas.sheetChart j_n).left_inv hy_src
      rw [D.atlas.sheetChart_symm_apply j_n a_n ha_n_V] at hsymm
      calc D.atlas.G j_n a_n = D.atlas.immersion (D.atlas.ιMap j_n ⟨a_n, ha_n_V⟩) := rfl
        _ = D.atlas.immersion y_n := by rw [hsymm]
        _ = x k_n := rfl
    have hG_smooth : ContDiffOn ℝ ∞ (D.atlas.G j_n) (D.atlas.V j_n) := D.atlas.smooth j_n
    have hG_diff_at : ∀ z ∈ D.atlas.V j_n, DifferentiableAt ℝ (D.atlas.G j_n) z := fun z hz ↦
      ((hG_smooth.contDiffAt ((D.atlas.isOpen_V j_n).mem_nhds hz)).differentiableAt (by simp))
    have hG_cont_at : ContinuousAt (D.atlas.G j_n) a_n := (hG_diff_at a_n ha_n_V).continuousAt
    have hG_fderiv_cont : ContinuousAt (fderiv ℝ (D.atlas.G j_n)) a_n :=
      ((hG_smooth.contDiffAt ((D.atlas.isOpen_V j_n).mem_nhds ha_n_V)).fderiv_right
        (m := 1) (by simp)).continuousAt
    have hrad_orth : ∀ v : Plane, ⟪fderiv ℝ (D.atlas.G j_n) a_n v, u k_n⟫_ℝ = 0 := by
      intro v
      have h0 : ⟪fderiv ℝ (D.atlas.G j_n) a_n v, x k_n - q⟫_ℝ = 0 := by
        by_contra hne
        exact ((radial_sq_mfderiv_ne_zero_iff D.atlas q y_n).mpr ⟨v, hne⟩) (hy₀_crit (φ k_n))
      dsimp only [u, u₀]
      rw [real_inner_smul_right, h0, mul_zero]
    let R_n := a k_n * δ_in / 2
    have hR_n_pos : 0 < R_n := by dsimp only [R_n, a]; positivity [ha₀.1, hδ_in.1, hr_pos k_n]
    have hx_in_half : x k_n ∈ ball (p k_n) R_n :=
      ball_subset_ball (by dsimp only [R_n]; linarith [mul_pos (mul_pos ha₀.1 (hr_pos k_n)) hδ_in.1])
        (hN₀ k_n (Nat.le_add_right N₀ n)).2.2.2.2.2
    let U_dom : Set Plane := D.atlas.V j_n ∩ D.atlas.G j_n ⁻¹' ball (p k_n) R_n
    have hU_open : IsOpen U_dom :=
      isOpen_iff_mem_nhds.mpr fun z hz ↦
        Filter.inter_mem ((D.atlas.isOpen_V j_n).mem_nhds hz.1)
          ((hG_diff_at z hz.1).continuousAt.eventually (isOpen_ball.mem_nhds hz.2))
    have ha_n_U : a_n ∈ U_dom := ⟨ha_n_V, by
      change D.atlas.G j_n a_n ∈ ball (p k_n) R_n
      rwa [hGa_n]⟩
    have hU_cov : U_dom ⊆ ⋃ l : Fin m_u,
        closure (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support) := by
      intro z hz
      have hGz_supp : D.atlas.G j_n z ∈ (surfaceVarifoldMass W).support := by
        rw [hW_nu]
        have : D.atlas.G j_n z ∈ range D.atlas.immersion :=
          ⟨D.atlas.ιMap j_n ⟨z, hz.1⟩, rfl⟩
        rw [D.range_eq] at this
        exact this.1
      have hGz_in : D.atlas.G j_n z ∈ ball (p k_n) (a k_n * δ_in) :=
        ball_subset_ball (by dsimp only [R_n]; linarith [mul_pos (mul_pos ha₀.1 (hr_pos k_n)) hδ_in.1])
          hz.2
      obtain ⟨l, hl⟩ : ∃ l : Fin m_u, D.atlas.G j_n z ∈
          (surfaceVarifoldMass (V_arr n l)).support := by
        by_contra hall
        push Not at hall
        have hpos := (Measure.mem_support_iff_forall (D.atlas.G j_n z)).mp hGz_supp
          (ball (p k_n) (a k_n * δ_in) ∩ ⋂ l : Fin m_u,
            ((surfaceVarifoldMass (V_arr n l)).support)ᶜ)
          (Filter.inter_mem (isOpen_ball.mem_nhds hGz_in)
            (Filter.iInter_mem.mpr fun l ↦
              Measure.isClosed_support.isOpen_compl.mem_nhds (hall l)))
        have hzero : surfaceVarifoldMass W
            (ball (p k_n) (a k_n * δ_in) ∩ ⋂ l : Fin m_u,
              ((surfaceVarifoldMass (V_arr n l)).support)ᶜ) = 0 := by
          rw [(hV_sum n).mass (isOpen_ball.measurableSet.inter
            (MeasurableSet.iInter fun l ↦ Measure.isClosed_support.isOpen_compl.measurableSet))
            inter_subset_left]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          exact measure_mono_null (inter_subset_right.trans (iInter_subset _ l))
            Measure.measure_compl_support
        exact hpos.ne' hzero
      exact mem_iUnion.mpr ⟨l, subset_closure hl⟩
    obtain ⟨l, hl_cl⟩ := mem_closure_interior_of_finite_closed_cover
      hU_open (fun _ ↦ isClosed_closure) hU_cov a_n ha_n_U
    have hclose_ev : ∀ᶠ z in 𝓝 a_n,
        z ∈ U_dom ∧
        ‖D.atlas.G j_n z - x k_n‖ < r k_n * (1 / ((n : ℝ) + 1)) ∧
        ‖(LinearMap.range (fderiv ℝ (D.atlas.G j_n) z).toLinearMap).starProjection (u k_n)‖ <
          1 / 16 := by
      have h1 : ∀ᶠ z in 𝓝 a_n, z ∈ U_dom := hU_open.mem_nhds ha_n_U
      have h2 : ∀ᶠ z in 𝓝 a_n, ‖D.atlas.G j_n z - x k_n‖ < r k_n * (1 / ((n : ℝ) + 1)) := by
        have ht : Tendsto (fun z ↦ ‖D.atlas.G j_n z - x k_n‖) (𝓝 a_n) (𝓝 0) := by
          have := (hG_cont_at.sub (continuousAt_const (y := x k_n))).norm.tendsto
          simpa [hGa_n] using this
        exact ht.eventually (gt_mem_nhds (by positivity [hr_pos k_n]))
      have h3 : ∀ᶠ z in 𝓝 a_n,
          ‖(LinearMap.range (fderiv ℝ (D.atlas.G j_n) z).toLinearMap).starProjection (u k_n)‖ <
            1 / 16 := by
        -- Let `A₀ := fderiv ℝ (D.atlas.G j_n) a_n`, `e₁ := A₀ (1, 0)`, `e₂ := A₀ (0, 1)`.
        -- Since `A₀` is injective on `Plane`, the Gram matrix `⟨A₀ e_i, A₀ e_j⟩` is positive
        -- definite (hence invertible). Using continuity of `fderiv ℝ (D.atlas.G j_n)` at `a_n`,
        -- for any `z` near `a_n` the projection of `u k_n` onto `range (fderiv ℝ (D.atlas.G j_n) z)`
        -- has small norm because `⟪fderiv ℝ (D.atlas.G j_n) z v, u k_n⟫ = O(‖fderiv z - A₀‖)`.
        have hG_inj_fderiv : ∀ z ∈ D.atlas.V j_n, Function.Injective (fderiv ℝ (D.atlas.G j_n) z) := by
          intro z hz
          have hleft : HasFDerivAt (fun w ↦ D.atlas.p j_n (D.atlas.G j_n w))
              ((D.atlas.p j_n).comp (fderiv ℝ (D.atlas.G j_n) z)) z :=
            (D.atlas.p j_n).hasFDerivAt.comp z (hG_diff_at z hz).hasFDerivAt
          have heq_id : (fun w ↦ D.atlas.p j_n (D.atlas.G j_n w)) =ᶠ[𝓝 z] id :=
            Filter.mem_of_superset ((D.atlas.isOpen_V j_n).mem_nhds hz)
              fun w hw ↦ (D.atlas.chart j_n).2.2.2.1 w hw
          have hcomp_id : (D.atlas.p j_n).comp (fderiv ℝ (D.atlas.G j_n) z) =
              ContinuousLinearMap.id ℝ Plane :=
            hleft.unique ((hasFDerivAt_id z).congr_of_eventuallyEq heq_id)
          exact Function.LeftInverse.injective (fun v ↦ by
            have := congrArg (fun L : Plane →L[ℝ] Plane ↦ L v) hcomp_id
            simpa using this)
        let A₀ := fderiv ℝ (D.atlas.G j_n) a_n
        have hinj₀ : Function.Injective A₀ := hG_inj_fderiv a_n ha_n_V
        -- Even simpler: by compactness of the unit sphere in `Plane`, `∃ c > 0, ∀ v, c ‖v‖ ≤ ‖A₀ v‖`.
        obtain ⟨c₀, hc₀_pos, hc₀⟩ : ∃ c₀ > 0, ∀ v : Plane, c₀ * ‖v‖ ≤ ‖A₀ v‖ := by
          have hne_sph : (sphere (0 : Plane) 1).Nonempty := by
            refine ⟨(1, 0), ?_⟩
            simp [Prod.norm_def]
          obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
            (isCompact_sphere (0 : Plane) 1).exists_isMinOn hne_sph
              (A₀.continuous.norm.continuousOn)
          have hpos : 0 < ‖A₀ v₀‖ := norm_pos_iff.mpr fun h0 ↦ by
            have hv0 : v₀ = 0 := hinj₀ (by simpa using h0)
            rw [mem_sphere_zero_iff_norm, hv0, norm_zero] at hv₀_mem
            norm_num at hv₀_mem
          refine ⟨‖A₀ v₀‖, hpos, fun v ↦ ?_⟩
          by_cases hv : v = 0
          · simp [hv]
          · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
            have hmem : ‖v‖⁻¹ • v ∈ sphere (0 : Plane) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
                inv_mul_cancel₀ hvn.ne']
            have hle : ‖A₀ v₀‖ ≤ ‖A₀ (‖v‖⁻¹ • v)‖ := hv₀_min hmem
            rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
              le_inv_mul_iff₀ hvn] at hle
            linarith
        let ε_d : ℝ := min (c₀ / 2) (c₀ / 64)
        have hε_d_pos : 0 < ε_d := lt_min (by positivity) (by positivity)
        have hfd_ev : ∀ᶠ z in 𝓝 a_n, ‖fderiv ℝ (D.atlas.G j_n) z - A₀‖ < ε_d := by
          have := (hG_fderiv_cont.sub (continuousAt_const (y := A₀))).norm.tendsto
          have ht : Tendsto (fun z ↦ ‖fderiv ℝ (D.atlas.G j_n) z - A₀‖) (𝓝 a_n) (𝓝 0) := by
            simpa [A₀] using this
          exact ht.eventually (gt_mem_nhds hε_d_pos)
        filter_upwards [hfd_ev] with z hz_d
        let Az := fderiv ℝ (D.atlas.G j_n) z
        let Lz := LinearMap.range Az.toLinearMap
        let proj := Lz.starProjection (u k_n)
        change ‖proj‖ < 1 / 16
        have hproj_mem : proj ∈ Lz := (Lz.orthogonalProjectionOnto (u k_n)).property
        obtain ⟨v, hv⟩ := hproj_mem
        have hv_eq : Az v = proj := hv
        by_cases hp0 : proj = 0
        · rw [hp0, norm_zero]; norm_num
        · have hp_pos : 0 < ‖proj‖ := norm_pos_iff.mpr hp0
          have hnorm_v : (c₀ / 2) * ‖v‖ ≤ ‖proj‖ := by
            have h1 : ‖(Az - A₀) v‖ ≤ ‖Az - A₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            have h2 : ‖Az - A₀‖ ≤ c₀ / 2 := hz_d.le.trans (min_le_left _ _)
            have h3 : ‖A₀ v‖ - ‖(Az - A₀) v‖ ≤ ‖Az v‖ := by
              have := norm_sub_norm_le (A₀ v) ((A₀ - Az) v)
              have heq : A₀ v - (A₀ - Az) v = Az v := by simp
              rw [heq, show ‖(A₀ - Az) v‖ = ‖(Az - A₀) v‖ by rw [← norm_neg]; simp] at this
              exact this
            rw [hv_eq] at h3
            nlinarith [hc₀ v, norm_nonneg v]
          have hinner_sq : ‖proj‖ ^ 2 = ⟪Az v, u k_n⟫_ℝ := by
            have horth : ⟪proj, u k_n - proj⟫_ℝ = 0 :=
              (Lz.sub_starProjection_mem_orthogonal (u k_n)) proj
                (Lz.orthogonalProjectionOnto (u k_n)).property
            rw [hv_eq, ← real_inner_self_eq_norm_sq]
            have := inner_sub_right (𝕜 := ℝ) proj (u k_n) proj
            linarith
          have hinner_le : |⟪Az v, u k_n⟫_ℝ| ≤ (c₀ / 64) * ‖v‖ := by
            have hsplit : ⟪Az v, u k_n⟫_ℝ = ⟪(Az - A₀) v, u k_n⟫_ℝ := by
              have : Az v = A₀ v + (Az - A₀) v := by simp
              rw [this, inner_add_left, hrad_orth v, zero_add]
            rw [hsplit]
            calc |⟪(Az - A₀) v, u k_n⟫_ℝ|
                ≤ ‖(Az - A₀) v‖ * ‖u k_n‖ := abs_real_inner_le_norm _ _
              _ = ‖(Az - A₀) v‖ := by rw [hu_norm k_n, mul_one]
              _ ≤ ‖Az - A₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (c₀ / 64) * ‖v‖ := by
                  gcongr; exact hz_d.le.trans (min_le_right _ _)
          have hsq_le : ‖proj‖ ^ 2 ≤ (1 / 32 : ℝ) * ‖proj‖ := by
            calc ‖proj‖ ^ 2 = ⟪Az v, u k_n⟫_ℝ := hinner_sq
              _ ≤ |⟪Az v, u k_n⟫_ℝ| := le_abs_self _
              _ ≤ (c₀ / 64) * ‖v‖ := hinner_le
              _ = (1 / 32 : ℝ) * ((c₀ / 2) * ‖v‖) := by ring
              _ ≤ (1 / 32 : ℝ) * ‖proj‖ := by gcongr
          nlinarith [hp_pos]
      exact h1.and (h2.and h3)
    obtain ⟨a', ha'_close, ha'_int⟩ := mem_closure_iff_nhds.mp hl_cl _ hclose_ev
    have ha'_supp : D.atlas.G j_n a' ∈ (surfaceVarifoldMass (V_arr n l)).support := by
      have hsub_cl : interior (closure (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support)) ∩
          U_dom ⊆ D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support := by
        intro z ⟨hz_i, hz_U⟩
        have hmem_cl : z ∈ closure (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support) :=
          interior_subset hz_i
        have hc : ContinuousAt (D.atlas.G j_n) z := (hG_diff_at z hz_U.1).continuousAt
        by_contra hnot_z
        have hev_z : ∀ᶠ w in 𝓝 z,
            D.atlas.G j_n w ∉ (surfaceVarifoldMass (V_arr n l)).support :=
          hc.eventually (Measure.isClosed_support.isOpen_compl.mem_nhds hnot_z)
        obtain ⟨w, hw_not, hw_in⟩ := mem_closure_iff_nhds.mp hmem_cl _ hev_z
        exact hw_not hw_in
      exact hsub_cl ⟨ha'_int, ha'_close.1⟩
    refine ⟨l, D.atlas.G j_n a', LinearMap.range (fderiv ℝ (D.atlas.G j_n) a').toLinearMap,
      ?_, ha'_supp, ha'_close.1.2, ha'_close.2.1, ha'_close.2.2, ?_⟩
    · have hinj : Function.Injective (fderiv ℝ (D.atlas.G j_n) a') := by
        have hleft : HasFDerivAt (fun w ↦ D.atlas.p j_n (D.atlas.G j_n w))
            ((D.atlas.p j_n).comp (fderiv ℝ (D.atlas.G j_n) a')) a' :=
          (D.atlas.p j_n).hasFDerivAt.comp a' (hG_diff_at a' ha'_close.1.1).hasFDerivAt
        have heq_id : (fun w ↦ D.atlas.p j_n (D.atlas.G j_n w)) =ᶠ[𝓝 a'] id :=
          Filter.mem_of_superset ((D.atlas.isOpen_V j_n).mem_nhds ha'_close.1.1)
            fun w hw ↦ (D.atlas.chart j_n).2.2.2.1 w hw
        have hcomp_id : (D.atlas.p j_n).comp (fderiv ℝ (D.atlas.G j_n) a') =
            ContinuousLinearMap.id ℝ Plane :=
          hleft.unique ((hasFDerivAt_id a').congr_of_eventuallyEq heq_id)
        exact Function.LeftInverse.injective (fun v ↦ by
          have := congrArg (fun L : Plane →L[ℝ] Plane ↦ L v) hcomp_id
          simpa using this)
      rw [LinearMap.finrank_range_of_inj hinj]
      change Module.finrank ℝ (ℝ × ℝ) = 2
      rw [Module.finrank_prod, Module.finrank_self]
    · intro v hv
      obtain ⟨w, rfl⟩ := hv
      -- Since `a' ∈ interior (closure F) ∩ U_dom`, every ball around `a'` meets `F`!
      have ha'_int_F : a' ∈ interior (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support) := by
        have hsub_F : interior (closure (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support)) ∩
            U_dom ⊆ D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support := by
          intro z ⟨hz_i, hz_U⟩
          have hc : ContinuousAt (D.atlas.G j_n) z := (hG_diff_at z hz_U.1).continuousAt
          by_contra hnot_z
          have hev_z := hc.eventually (Measure.isClosed_support.isOpen_compl.mem_nhds hnot_z)
          obtain ⟨w', hw'_not, hw'_in⟩ := mem_closure_iff_nhds.mp (interior_subset hz_i) _ hev_z
          exact hw'_not hw'_in
        exact mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (Filter.inter_mem (isOpen_interior.mem_nhds ha'_int)
            (hU_open.mem_nhds ha'_close.1)) hsub_F)
      exact exists_secant_sequence_of_mem_interior (hG_diff_at a' ha'_close.1.1) ha'_int_F w
  choose l_seq x'_seq L_tan hL_tan_dim hx'_supp hx'_ball hx'_dist hL_tan_proj hcone_seq using hpick
  -- Step 8 (Unconditional, Zero Hooks):
  -- Pass to a subsequence where `l_seq` is constant `= l₀ : Fin m_u`, extract rescaled
  -- macro unit component limits `C : Fin m_u → Measure`, prove `C l₀` is stationary with
  -- exact density 1 on `U := ball u_inf (a₀ * δ_in)`, blow up `C l₀` at `u_inf` to a single
  -- plane `P_star ∈ F₀` (`u_inf ∈ P_star`), transfer height flatness from `P_star` to `C l₀`
  -- to `V_arr`, and apply `exists_unit_normal_dist_le_of_height_flat` +
  -- `false_of_normal_approx_and_radial_orthogonal`!
  have hshift : Tendsto (fun n : ℕ ↦ N₀ + n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left n N₀) tendsto_id
  let R_U : ℝ := a₀ * δ_in
  have hR_U_pos : 0 < R_U := mul_pos ha₀.1 hδ_in.1
  let U_res : Set E := ball u_inf R_U
  -- 8A: Subsequence where `l_seq` is constant `= l₀`
  obtain ⟨l₀, hl₀_freq⟩ : ∃ l₀ : Fin m_u, ∃ᶠ n in atTop, l_seq n = l₀ := by
    by_contra hall
    push Not at hall
    have hfin : ∀ᶠ n in atTop, ∀ l : Fin m_u, l_seq n ≠ l :=
      eventually_all.mpr hall
    obtain ⟨n, hn⟩ := hfin.exists
    exact hn (l_seq n) rfl
  obtain ⟨φ_l, hφ_l_mono, hφ_l_eq⟩ := extraction_of_frequently_atTop hl₀_freq
  -- Shift sequences along `φ_l`
  let r₁ : ℕ → ℝ := fun n ↦ r (N₀ + φ_l n)
  let V₁ : ℕ → Fin m_u → Measure (SurfaceVarifoldPoint E) := fun n ↦ V_arr (φ_l n)
  let x'₁ : ℕ → E := fun n ↦ x'_seq (φ_l n)
  let L₁ : ℕ → Submodule ℝ E := fun n ↦ L_tan (φ_l n)
  have hr₁_pos : ∀ n, 0 < r₁ n := fun n ↦ hr_pos (N₀ + φ_l n)
  have hr₁_zero : Tendsto r₁ atTop (𝓝 0) := (hr_zero.comp hshift).comp hφ_l_mono.tendsto_atTop
  have hCW₁ : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r₁ n) W) atTop C_W :=
    (hCW_conv.comp hshift).comp hφ_l_mono.tendsto_atTop
  have hsum₁ : ∀ n, IsLocalComponentSum W (V₁ n) (ball (q + r₁ n • u_inf) (a₀ * r₁ n * δ_in)) :=
    fun n ↦ hV_sum (φ_l n)
  have hub₁ : ∀ n l, ∀ z ∈ closedBall (q + r₁ n • u_inf) (a₀ * r₁ n * δ_in),
      ∀ s ∈ Ioc (0 : ℝ) (a₀ * r₁ n * δ_in),
        (surfaceVarifoldMass (V₁ n l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2 :=
    fun n l ↦ hV_up (φ_l n) l
  -- 8B: Extract regular vague limits `C_lim : Fin m_u → Measure` via `rescaled_macro_components_subseq_limit`
  obtain ⟨C_lim, ψ, hψ_mono, hC_reg, hC_conv, hC_ub⟩ :=
    rescaled_macro_components_subseq_limit hr₁_pos ha₀.1 hδ_in.1 hη_pos hCW₁ hsum₁ hub₁
  let _ : ∀ l, (C_lim l).Regular := hC_reg
  let _ : ∀ l, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (C_lim l)) :=
    fun l ↦ isFiniteMeasureOnCompacts_surfaceVarifoldMass (C_lim l)
  let r₂ : ℕ → ℝ := fun n ↦ r₁ (ψ n)
  let V₂ : ℕ → Fin m_u → Measure (SurfaceVarifoldPoint E) := fun n ↦ V₁ (ψ n)
  let x'₂ : ℕ → E := fun n ↦ x'₁ (ψ n)
  let L₂ : ℕ → Submodule ℝ E := fun n ↦ L₁ (ψ n)
  have hr₂_pos : ∀ n, 0 < r₂ n := fun n ↦ hr₁_pos (ψ n)
  have hr₂_zero : Tendsto r₂ atTop (𝓝 0) := hr₁_zero.comp hψ_mono.tendsto_atTop
  have hCW₂ : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r₂ n) W) atTop C_W :=
    hCW₁.comp hψ_mono.tendsto_atTop
  have hV₂_weak : ∀ n l, IsWeakStaticSurfaceShrinkerOn (V₂ n l) (ball (q + r₂ n • u_inf) (r₂ n * R_U)) :=
    fun n l ↦ by
      have h := hV_weak (φ_l (ψ n)) l
      rwa [show a₀ * r₂ n * δ_in = r₂ n * R_U by dsimp only [R_U]; ring] at h
  have hV₂_low : ∀ n l, ∀ z ∈ (surfaceVarifoldMass (V₂ n l)).support,
      z ∈ ball (q + r₂ n • u_inf) (r₂ n * R_U) →
        ∃ d_l : ℝ, Real.pi ≤ d_l ∧
          Tendsto (fun s ↦ (surfaceVarifoldMass (V₂ n l)).real (ball z s) / s ^ 2) (𝓝[>] 0) (𝓝 d_l) :=
    fun n l ↦ by
      have h := hV_low (φ_l (ψ n)) l
      rwa [show a₀ * r₂ n * δ_in = r₂ n * R_U by dsimp only [R_U]; ring] at h
  have hsum_eq : C_W.restrict (Prod.fst ⁻¹' U_res) =
      ∑ l, (C_lim l).restrict (Prod.fst ⁻¹' U_res) :=
    rescaled_component_sum_eq_restrict hr₂_pos hCW₂ hC_conv fun n ↦ by
      simpa only [R_U, show r₂ n * (a₀ * δ_in) = a₀ * r₂ n * δ_in by ring] using hsum₁ (ψ n)
  -- 8C: Stationarity, monotonicity, lower bound, and `u_inf ∈ support(C_lim l₀)`
  have hC_stat : ∀ l, ∀ (Y : E → E), ContDiff ℝ 1 Y → HasCompactSupport Y → tsupport Y ⊆ U_res →
      surfaceVarifoldFirstVariation (C_lim l) Y = 0 :=
    fun l Y hY hYc hYS ↦ by
      let _ : ∀ n, (V₂ n l).Regular := fun n ↦ (hsum₁ (ψ n)).1 l
      exact firstVariation_eq_zero_of_rescaled_weak_limits hr₂_pos hr₂_zero
        (fun n ↦ hV₂_weak n l) (hC_conv l) hY hYc hYS
  have hC_mono : ∀ l, ∀ w ∈ U_res, ∀ R : ℝ, ball w R ⊆ U_res →
      ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ ≤ R →
        (surfaceVarifoldMass (C_lim l)).real (ball w s₁) / (Real.pi * s₁ ^ 2) ≤
          (surfaceVarifoldMass (C_lim l)).real (ball w s₂) / (Real.pi * s₂ ^ 2) :=
    fun l w _ R hSub s₁ s₂ hs₁ hs₁₂ hs₂ ↦ by
      let _ : ∀ n, (V₂ n l).Regular := fun n ↦ (hsum₁ (ψ n)).1 l
      exact limit_ball_ratio_mono_on hr₂_pos hr₂_zero (fun n ↦ hV₂_weak n l) (hC_conv l)
        hSub hs₁ hs₁₂ hs₂
  -- `x'₂ n` rescaled converges to `u_inf`
  have hx'₂_tend : Tendsto (fun n ↦ (r₂ n)⁻¹ • (x'₂ n - q)) atTop (𝓝 u_inf) := by
    have h1 : Tendsto (fun n ↦ u (N₀ + φ_l (ψ n))) atTop (𝓝 u_inf) :=
      (hu_tend.comp hshift).comp (hφ_l_mono.comp hψ_mono).tendsto_atTop
    have h2 : Tendsto (fun n ↦ (r₂ n)⁻¹ • (x'₂ n - x (N₀ + φ_l (ψ n)))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (hφ_l_mono.comp hψ_mono).tendsto_atTop))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₂_pos n).le)]
      calc (r₂ n)⁻¹ * ‖x'₂ n - x (N₀ + φ_l (ψ n))‖
          ≤ (r₂ n)⁻¹ * (r₂ n * (1 / ((φ_l (ψ n) : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (hx'_dist (φ_l (ψ n))).le (inv_nonneg.mpr (hr₂_pos n).le)
        _ = 1 / ((φ_l (ψ n) : ℝ) + 1) := by field_simp [(hr₂_pos n).ne']
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [u, u₀, x, x₀, r₂, r₁, x'₂, x'₁]
    rw [← smul_add]; congr 1; abel
  have hu_supp_C : u_inf ∈ (surfaceVarifoldMass (C_lim l₀)).support ∧
      ∀ s : ℝ, 0 < s → ball u_inf s ⊆ U_res →
        ENNReal.ofReal (Real.pi * s ^ 2) ≤ surfaceVarifoldMass (C_lim l₀) (ball u_inf s) := by
    let _ : ∀ n, (V₂ n l₀).Regular := fun n ↦ (hsum₁ (ψ n)).1 l₀
    exact limit_lower_ball_mass_of_moving_support hr₂_pos hr₂_zero
      (fun n ↦ hV₂_weak n l₀) (fun n ↦ hV₂_low n l₀) (hC_conv l₀)
      hx'₂_tend (fun n ↦ by
        have heq : q + r₂ n • ((r₂ n)⁻¹ • (x'₂ n - q)) = x'₂ n := by
          rw [smul_inv_smul₀ (hr₂_pos n).ne', add_sub_cancel]
        rw [heq]; simpa only [V₂, V₁, x'₂, x'₁, ← hφ_l_eq (ψ n)] using hx'_supp (φ_l (ψ n)))
      (mem_ball_self hR_U_pos)
  -- Lower ball mass bound at EVERY support point `w ∈ support(C_lim l) ∩ U_res`
  have hC_supp_low : ∀ l : Fin m_u, ∀ w ∈ (surfaceVarifoldMass (C_lim l)).support, w ∈ U_res →
      ∀ s : ℝ, 0 < s → ball w s ⊆ U_res →
        ENNReal.ofReal (Real.pi * s ^ 2) ≤ surfaceVarifoldMass (C_lim l) (ball w s) := by
    intro l w hw_supp hw_U
    have hex_n : ∀ j N : ℕ, ∃ n ≥ N, ∃ z ∈ ball w (1 / ((j : ℝ) + 1)),
        q + r₂ n • z ∈ (surfaceVarifoldMass (V₂ n l)).support := by
      intro j N
      let _ : ∀ n, (V₂ n l).Regular := fun n ↦ (hsum₁ (ψ n)).1 l
      let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (C_lim l)) :=
        isFiniteMeasureOnCompacts_surfaceVarifoldMass (C_lim l)
      let _ : ∀ n, IsFiniteMeasureOnCompacts
          (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l))) :=
        fun n ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr₂_pos n) (V₂ n l)
          isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have hj_pos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have hpos : 0 < surfaceVarifoldMass (C_lim l) (ball w (1 / ((j : ℝ) + 1))) :=
        (Metric.nhds_basis_ball.mem_measureSupport.mp hw_supp) (1 / ((j : ℝ) + 1)) hj_pos
      have hev := eventually_measure_open_gt_of_vague_tendsto' (hC_conv l).surfaceVarifoldMass
        isOpen_ball hpos
      obtain ⟨n, hn_pos, hn_ge⟩ := (hev.and (Filter.eventually_ge_atTop N)).exists
      have hne_inter : (ball w (1 / ((j : ℝ) + 1)) ∩
          (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l))).support).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hzero : surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l))
            (ball w (1 / ((j : ℝ) + 1))) = 0 := by
          have hsub : ball w (1 / ((j : ℝ) + 1)) ⊆
              (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l))).supportᶜ := by
            intro z hz hz'
            have : z ∈ (∅ : Set E) := hempty ▸ ⟨hz, hz'⟩
            exact this
          exact measure_mono_null hsub Measure.measure_compl_support
        exact hn_pos.ne' hzero
      obtain ⟨z, hz_ball, hz_supp⟩ := hne_inter
      refine ⟨n, hn_ge, z, hz_ball, ?_⟩
      rw [Measure.mem_support_iff_forall]
      intro U' hU'
      obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (q + r₂ n • z)
        (by
          obtain ⟨V', hV'_sub, hV'_open, hV'_mem⟩ := _root_.mem_nhds_iff.mp hU'
          exact mem_interior_iff_mem_nhds.mpr hU')
      have hres_pos : 0 < surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l))
          (ball z ((r₂ n)⁻¹ * δ')) :=
        (Measure.mem_support_iff_forall z).mp hz_supp _
          (Metric.ball_mem_nhds z (mul_pos (inv_pos.mpr (hr₂_pos n)) hδ'_pos))
      rw [surfaceVarifoldMass_parabolicRescale_apply q (hr₂_pos n) isOpen_ball.measurableSet] at hres_pos
      have hpre_sub : (fun x : E ↦ (r₂ n)⁻¹ • (x - q)) ⁻¹' ball z ((r₂ n)⁻¹ * δ') ⊆ U' := by
        intro x hx
        apply interior_subset
        apply hδ'_sub
        rw [mem_preimage, mem_ball, dist_eq_norm] at hx
        rw [mem_ball, dist_eq_norm]
        have heq : x - (q + r₂ n • z) = r₂ n • ((r₂ n)⁻¹ • (x - q) - z) := by
          rw [smul_sub, smul_inv_smul₀ (hr₂_pos n).ne']; abel
        rw [heq, norm_smul, Real.norm_of_nonneg (hr₂_pos n).le]
        calc r₂ n * ‖(r₂ n)⁻¹ • (x - q) - z‖ < r₂ n * ((r₂ n)⁻¹ * δ') :=
              mul_lt_mul_of_pos_left hx (hr₂_pos n)
          _ = δ' := by field_simp [(hr₂_pos n).ne']
      have hball_pos : 0 < surfaceVarifoldMass (V₂ n l)
          ((fun x : E ↦ (r₂ n)⁻¹ • (x - q)) ⁻¹' ball z ((r₂ n)⁻¹ * δ')) := by
        by_contra h0
        have : surfaceVarifoldMass (V₂ n l) _ = 0 := le_antisymm (not_lt.mp h0) (bot_le)
        simp [this] at hres_pos
      exact hball_pos.trans_le (measure_mono hpre_sub)
    let pick : ℕ → {p : ℕ × E // p.2 ∈ ball w (1 / ((0 : ℝ) + 1)) ∨ True} := fun j ↦
      Nat.rec
        (⟨((hex_n 0 0).choose, (hex_n 0 0).choose_spec.2.choose), Or.inr trivial⟩)
        (fun k prev ↦ ⟨((hex_n (k + 1) (prev.1.1 + 1)).choose,
          (hex_n (k + 1) (prev.1.1 + 1)).choose_spec.2.choose), Or.inr trivial⟩) j
    let idx : ℕ → ℕ := fun j ↦ (pick j).1.1
    let w_seq : ℕ → E := fun j ↦ (pick j).1.2
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
      have hk := (hex_n (k + 1) ((pick k).1.1 + 1)).choose_spec.1
      change (pick k).1.1 < (hex_n (k + 1) ((pick k).1.1 + 1)).choose
      omega
    have hw_ball : ∀ j : ℕ, w_seq j ∈ ball w (1 / ((j : ℝ) + 1)) := fun j ↦ by
      cases j with
      | zero => exact (hex_n 0 0).choose_spec.2.choose_spec.1
      | succ k => exact (hex_n (k + 1) ((pick k).1.1 + 1)).choose_spec.2.choose_spec.1
    have hw_supp : ∀ j : ℕ, q + r₂ (idx j) • w_seq j ∈ (surfaceVarifoldMass (V₂ (idx j) l)).support := fun j ↦ by
      cases j with
      | zero => exact (hex_n 0 0).choose_spec.2.choose_spec.2
      | succ k => exact (hex_n (k + 1) ((pick k).1.1 + 1)).choose_spec.2.choose_spec.2
    have hw_tend : Tendsto w_seq atTop (𝓝 w) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ (mem_ball.mp (hw_ball n)).trans (lt_of_le_of_lt (by
        have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact one_div_le_one_div_of_le (by positivity) h1) hN)⟩
    let _ : ∀ n, (V₂ n l).Regular := fun n ↦ (hsum₁ (ψ n)).1 l
    exact (limit_lower_ball_mass_of_moving_support (fun k ↦ hr₂_pos (idx k))
      (hr₂_zero.comp hidx_mono.tendsto_atTop)
      (fun k ↦ hV₂_weak (idx k) l) (fun k ↦ hV₂_low (idx k) l)
      ((hC_conv l).comp hidx_mono.tendsto_atTop) hw_tend hw_supp hw_U).2
  -- 8D: Exact density 1 on `support(C_lim l₀) ∩ U_res` and blowup rigidity at `u_inf`
  have hC_density_one : ∀ w ∈ (surfaceVarifoldMass (C_lim l₀)).support, w ∈ U_res →
      Tendsto (fun s ↦ (surfaceVarifoldMass (C_lim l₀)).real (ball w s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
    intro w hw_supp hw_U
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball w hw_U
    let δ_w : ℝ := min δ₁ (R_U / 2)
    have hδ_w_pos : 0 < δ_w := lt_min hδ₁_pos (half_pos hR_U_pos)
    have hδ_w_sub : ball w δ_w ⊆ U_res := (ball_subset_ball (min_le_left _ _)).trans hδ₁_sub
    have hδ_w_lt : δ_w < R_U := (min_le_right _ _).trans_lt (by linarith)
    let f (l : Fin m_u) (s : ℝ) : ℝ :=
      (surfaceVarifoldMass (C_lim l)).real (ball w s) / (Real.pi * s ^ 2)
    let S_w : Finset (Fin m_u) :=
      Finset.univ.filter fun l ↦ w ∈ (surfaceVarifoldMass (C_lim l)).support
    have hdl : ∀ l : Fin m_u, ∃ d : ℝ,
        Tendsto (f l) (𝓝[>] 0) (𝓝 d) ∧
        (if l ∈ S_w then 1 ≤ d ∧ d ≤ 1 + η_H else d = 0) := by
      intro l
      by_cases hl : l ∈ S_w
      · have hmem : w ∈ (surfaceVarifoldMass (C_lim l)).support := (Finset.mem_filter.mp hl).2
        have hbd_lo : ∀ s ∈ Ioo (0 : ℝ) δ_w, 1 ≤ f l s := by
          intro s hs
          have hfin : surfaceVarifoldMass (C_lim l) (ball w s) ≠ ⊤ :=
            let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass (C_lim l)
            (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
              (isCompact_closedBall w s).measure_lt_top).ne
          have hle := hC_supp_low l w hmem hw_U s hs.1 ((ball_subset_ball hs.2.le).trans hδ_w_sub)
          rw [show f l s = (surfaceVarifoldMass (C_lim l)).real (ball w s) / (Real.pi * s ^ 2) from rfl,
            one_le_div (by positivity [hs.1]), Measure.real]
          exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
        have hbd_hi : ∀ s ∈ Ioo (0 : ℝ) δ_w, f l s ≤ 1 + η_H := by
          intro s hs
          have hfin : surfaceVarifoldMass (C_lim l) (ball w s) ≠ ⊤ :=
            let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass (C_lim l)
            (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
              (isCompact_closedBall w s).measure_lt_top).ne
          have hle := hC_ub l w (ball_subset_closedBall hw_U) s ⟨hs.1, hs.2.trans hδ_w_lt⟩
          rw [show f l s = (surfaceVarifoldMass (C_lim l)).real (ball w s) / (Real.pi * s ^ 2) from rfl,
            div_le_iff₀ (by positivity [hs.1]), Measure.real]
          have := (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).mp hle
          linarith
        let d := sInf (f l '' Ioo (0 : ℝ) δ_w)
        have hne : (f l '' Ioo (0 : ℝ) δ_w).Nonempty := ⟨f l (δ_w / 2), δ_w / 2, ⟨half_pos hδ_w_pos, by linarith⟩, rfl⟩
        have hbdd : BddBelow (f l '' Ioo (0 : ℝ) δ_w) := ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact hbd_lo s hs⟩
        have hd_lo : 1 ≤ d := le_csInf hne (by rintro _ ⟨s, hs, rfl⟩; exact hbd_lo s hs)
        have hd_hi : d ≤ 1 + η_H := (csInf_le hbdd ⟨δ_w / 2, ⟨half_pos hδ_w_pos, by linarith⟩, rfl⟩).trans
          (hbd_hi (δ_w / 2) ⟨half_pos hδ_w_pos, by linarith⟩)
        refine ⟨d, ?_, by simp [hl, hd_lo, hd_hi]⟩
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hs₀_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : d < d + ε)
        refine ⟨s₀, hs₀.1, fun s hs_pos hs_dist ↦ ?_⟩
        rw [Real.dist_eq, abs_lt]
        have hs_lt : s < s₀ := by
          rw [mem_Ioi] at hs_pos
          rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_dist
          exact hs_dist
        have hs_in : s ∈ Ioo (0 : ℝ) δ_w := ⟨hs_pos, hs_lt.trans hs₀.2⟩
        have hle_d : d ≤ f l s := csInf_le hbdd ⟨s, hs_in, rfl⟩
        have hle_s0 : f l s ≤ f l s₀ := hC_mono l w hw_U δ_w hδ_w_sub s s₀ hs_pos hs_lt hs₀.2.le
        constructor <;> linarith
      · have hnot : w ∉ (surfaceVarifoldMass (C_lim l)).support := fun h ↦
          hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
        obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp
          Measure.isClosed_support.isOpen_compl w hnot
        refine ⟨0, tendsto_const_nhds.congr' ?_, by simp [hl]⟩
        filter_upwards [Ioo_mem_nhdsGT hr0_pos] with s hs
        have hzero : surfaceVarifoldMass (C_lim l) (ball w s) = 0 :=
          measure_mono_null ((ball_subset_ball hs.2.le).trans hr0_sub) Measure.measure_compl_support
        simp [f, Measure.real, hzero]
    choose d hd_tend hd_bd using hdl
    let N_w : ℕ := ∑ P ∈ F_pl with P.val w = w, n_Q P
    have hsum_tend : Tendsto (fun s ↦ ∑ l : Fin m_u, f l s) (𝓝[>] 0) (𝓝 (∑ l : Fin m_u, d l)) := by
      have hgen : ∀ s_fin : Finset (Fin m_u),
          Tendsto (fun s ↦ ∑ l ∈ s_fin, f l s) (𝓝[>] 0) (𝓝 (∑ l ∈ s_fin, d l)) := by
        intro s_fin
        induction s_fin using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
            have hsum := (hd_tend a).add ih
            simpa only [Finset.sum_cons] using hsum
      exact hgen Finset.univ
    have hW_tend : Tendsto (fun s ↦ (surfaceVarifoldMass C_W).real (ball w s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 (N_w : ℝ)) := by
      have hev := eventually_ball_sum_plane_area F_pl n_Q w
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with s hs
      rw [hCW_eq]
      have hmass_eq : surfaceVarifoldMass (∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea) =
          ∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.area :=
        surfaceVarifoldMass_sum_markedArea F_pl n_Q
      simpa [hmass_eq, N_w] using hs.symm
    have hsum_eq_ev : (fun s ↦ ∑ l : Fin m_u, f l s) =ᶠ[𝓝[>] 0]
        (fun s ↦ (surfaceVarifoldMass C_W).real (ball w s) / (Real.pi * s ^ 2)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_w_pos] with s hs
      have hsub_pre : (Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' ball w s ⊆ Prod.fst ⁻¹' U_res :=
        preimage_mono ((ball_subset_ball hs.2.le).trans hδ_w_sub)
      have hm_eq : surfaceVarifoldMass C_W (ball w s) =
          ∑ l : Fin m_u, surfaceVarifoldMass (C_lim l) (ball w s) := by
        simp only [surfaceVarifoldMass, Measure.map_apply continuous_fst.measurable isOpen_ball.measurableSet]
        have h1 := congrArg (fun ν : Measure (SurfaceVarifoldPoint E) ↦ ν (Prod.fst ⁻¹' ball w s)) hsum_eq
        simpa [Measure.restrict_apply (continuous_fst.measurable isOpen_ball.measurableSet),
          Set.inter_eq_left.mpr hsub_pre, sum_apply] using h1
      have hfin_l : ∀ l : Fin m_u, surfaceVarifoldMass (C_lim l) (ball w s) ≠ ⊤ := fun l ↦
        let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass (C_lim l)
        (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
          (isCompact_closedBall w s).measure_lt_top).ne
      rw [show (surfaceVarifoldMass C_W).real (ball w s) =
          ∑ l : Fin m_u, (surfaceVarifoldMass (C_lim l)).real (ball w s) by
        simp only [Measure.real, hm_eq, ENNReal.toReal_sum (fun l _ ↦ hfin_l l)]]
      simp [f, Finset.sum_div]
    have hsum_d : ∑ l : Fin m_u, d l = (N_w : ℝ) :=
      tendsto_nhds_unique hsum_tend (hW_tend.congr' hsum_eq_ev.symm)
    have hsum_S : ∑ l ∈ S_w, d l = (N_w : ℝ) := by
      rw [← hsum_d]
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
      have := hd_bd l; simpa [hl] using this
    have hlo_N : (S_w.card : ℝ) ≤ (N_w : ℝ) := by
      rw [← hsum_S]
      calc (S_w.card : ℝ) = ∑ _l ∈ S_w, (1 : ℝ) := by simp
        _ ≤ ∑ l ∈ S_w, d l := Finset.sum_le_sum fun l hl ↦ by
            have h1 := hd_bd l; simp [hl] at h1; exact h1.1
    have hhi_N : (N_w : ℝ) < (S_w.card : ℝ) + 1 := by
      have h1 : (N_w : ℝ) ≤ ∑ _l ∈ S_w, (1 + η_H) := by
        rw [← hsum_S]
        exact Finset.sum_le_sum fun l hl ↦ by have h1 := hd_bd l; simp [hl] at h1; exact h1.2
      have hcard_le : (S_w.card : ℝ) ≤ (m_u : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S_w).trans_eq (Fintype.card_fin m_u)
      have h2 : ∑ _l ∈ S_w, (1 + η_H) = (S_w.card : ℝ) + (S_w.card : ℝ) * η_H := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      nlinarith [hη_small, hη_pos]
    have hN_eq : (N_w : ℝ) = (S_w.card : ℝ) := by
      have hle_nat : S_w.card ≤ N_w := by exact_mod_cast hlo_N
      have hlt_nat : N_w < S_w.card + 1 := by exact_mod_cast hhi_N
      have : N_w = S_w.card := by omega
      exact_mod_cast this
    have hsum_zero : ∑ l ∈ S_w, (d l - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_S, hN_eq]; simp
    have hl₀_mem : l₀ ∈ S_w := Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hw_supp⟩
    have hd_l₀_eq : d l₀ = 1 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun l hl ↦ by
        have h1 := hd_bd l; simp only [hl, ↓reduceIte] at h1; linarith [h1.1])).mp hsum_zero l₀ hl₀_mem
      linarith
    simpa [f, hd_l₀_eq] using hd_tend l₀
  -- Blow up `C_lim l₀` at `u_inf` to a stationary varifold `D_inf` with uniform disk mass `π * R²`
  let s_bu (m : ℕ) : ℝ := (R_U / 4) / ((m : ℝ) + 1)
  have hs_bu_pos : ∀ m, 0 < s_bu m := fun m ↦ by dsimp only [s_bu]; positivity
  have hs_bu_zero : Tendsto s_bu atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ ↦ (R_U / 4) * (1 / ((m : ℝ) + 1))) atTop (𝓝 ((R_U / 4) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R_U / 4)
    rw [mul_zero] at h
    exact h.congr fun m ↦ by dsimp only [s_bu]; ring
  let D_seq (m : ℕ) : Measure (SurfaceVarifoldPoint E) :=
    parabolicSurfaceVarifoldRescale u_inf (s_bu m) (C_lim l₀)
  let _ : ∀ m, (D_seq m).Regular := fun m ↦ regular_parabolicSurfaceVarifoldRescale u_inf (hs_bu_pos m) (C_lim l₀)
  have hD_unif : ∀ K : ℕ, ∃ M : ℝ≥0, ∀ m, D_seq m (Prod.fst ⁻¹' closedBall (0 : E) K) ≤ M := by
    intro K
    let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (C_lim l₀)) :=
      isFiniteMeasureOnCompacts_surfaceVarifoldMass (C_lim l₀)
    -- Bound for m large where s_bu m * (K+1) < R_U, and finite max for the rest
    let N_K : ℕ := Nat.ceil ((K : ℝ) + 1)
    have hbig : ∀ m ≥ N_K, D_seq m (Prod.fst ⁻¹' closedBall (0 : E) K) ≤
        ENNReal.ofReal (Real.pi * (1 + η_H) * ((K : ℝ) + 1) ^ 2) := by
      intro m hm
      have hsm_lt : s_bu m * ((K : ℝ) + 1) < R_U := by
        have h1 : (K : ℝ) + 1 ≤ (m : ℝ) + 1 := by
          have : (K : ℝ) + 1 ≤ (N_K : ℝ) := Nat.le_ceil _
          have : (N_K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have h2 : s_bu m * ((K : ℝ) + 1) ≤ R_U / 4 := by
          dsimp only [s_bu]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      calc D_seq m (Prod.fst ⁻¹' closedBall (0 : E) K)
          = surfaceVarifoldMass (D_seq m) (closedBall (0 : E) K) := by
            simp [surfaceVarifoldMass, Measure.map_apply continuous_fst.measurable isClosed_closedBall.measurableSet]
        _ ≤ surfaceVarifoldMass (D_seq m) (ball (0 : E) ((K : ℝ) + 1)) :=
            measure_mono (closedBall_subset_ball (by linarith))
        _ = ENNReal.ofReal ((s_bu m)⁻¹ ^ 2) *
              surfaceVarifoldMass (C_lim l₀) (ball u_inf (s_bu m * ((K : ℝ) + 1))) := by
            rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball u_inf 0 (hs_bu_pos m)]
            simp
        _ ≤ ENNReal.ofReal ((s_bu m)⁻¹ ^ 2) *
              ENNReal.ofReal (Real.pi * (1 + η_H) * (s_bu m * ((K : ℝ) + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left (hC_ub l₀ u_inf (mem_closedBall_self hR_U_pos.le)
              (s_bu m * ((K : ℝ) + 1)) ⟨by positivity [hs_bu_pos m], hsm_lt⟩) bot_le
        _ = ENNReal.ofReal (Real.pi * (1 + η_H) * ((K : ℝ) + 1) ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 1; field_simp [(hs_bu_pos m).ne']
    let M_fin : ℝ≥0 := Finset.sup (Finset.range N_K) fun m ↦
      (D_seq m (Prod.fst ⁻¹' closedBall (0 : E) K)).toNNReal
    refine ⟨max M_fin (Real.toNNReal (Real.pi * (1 + η_H) * ((K : ℝ) + 1) ^ 2)), fun m ↦ ?_⟩
    by_cases hm : m < N_K
    · have hfin_m : D_seq m (Prod.fst ⁻¹' closedBall (0 : E) K) ≠ ⊤ :=
        let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale u_inf (hs_bu_pos m) (C_lim l₀)
        let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass (D_seq m)
        by
          have : D_seq m (Prod.fst ⁻¹' closedBall (0 : E) K) =
              surfaceVarifoldMass (D_seq m) (closedBall (0 : E) K) := by
            simp [surfaceVarifoldMass, Measure.map_apply continuous_fst.measurable isClosed_closedBall.measurableSet]
          rw [this]; exact (isCompact_closedBall (0 : E) K).measure_lt_top.ne
      rw [← ENNReal.coe_toNNReal hfin_m]
      exact ENNReal.coe_le_coe.mpr ((Finset.le_sup (f := fun j ↦ (D_seq j (Prod.fst ⁻¹' closedBall (0 : E) K)).toNNReal) (Finset.mem_range.mpr hm)).trans (le_max_left _ _))
    · refine (hbig m (le_of_not_gt hm)).trans ?_
      rw [ENNReal.ofReal]
      exact ENNReal.coe_le_coe.mpr (le_max_right _ _)
  have hD_unif_K : ∀ K : Set (SurfaceVarifoldPoint E), IsCompact K →
      ∃ M : ℝ≥0, ∀ m, D_seq m K ≤ M := fun K hK ↦ by
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : E)
    obtain ⟨M, hM⟩ := hD_unif (Nat.ceil (max R 0))
    refine ⟨M, fun m ↦ (measure_mono ?_).trans (hM m)⟩
    intro p hp
    exact closedBall_subset_closedBall ((le_max_left R 0).trans (Nat.le_ceil _)) (hR ⟨p, hp, rfl⟩)
  obtain ⟨D_inf, χ, hχ_mono, hD_reg, hD_conv⟩ :=
    exists_vague_subseq_of_uniform_compact_mass D_seq hD_unif_K
  let _ : D_inf.Regular := hD_reg
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass D_inf) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass D_inf
  let _ : (surfaceVarifoldMass D_inf).Regular := inferInstance
  let s_χ (m : ℕ) : ℝ := s_bu (χ m)
  let _ : ∀ m, ((D_seq ∘ χ) m).Regular :=
    fun m ↦ regular_parabolicSurfaceVarifoldRescale u_inf (hs_bu_pos (χ m)) (C_lim l₀)
  let _ : ∀ m, IsFiniteMeasureOnCompacts ((D_seq ∘ χ) m) :=
    fun m ↦ isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale u_inf (hs_bu_pos (χ m)) (C_lim l₀)
  let _ : ∀ m, IsFiniteMeasureOnCompacts (surfaceVarifoldMass ((D_seq ∘ χ) m)) :=
    fun m ↦ isFiniteMeasureOnCompacts_surfaceVarifoldMass ((D_seq ∘ χ) m)
  have hs_χ_pos : ∀ m, 0 < s_χ m := fun m ↦ hs_bu_pos (χ m)
  have hs_χ_zero : Tendsto s_χ atTop (𝓝 0) := hs_bu_zero.comp hχ_mono.tendsto_atTop
  -- `D_inf` is stationary
  have hD_stat : IsStationarySurfaceVarifold D_inf := by
    intro Y hY hYc
    obtain ⟨K, hK⟩ := hYc.isCompact.isBounded.subset_ball (0 : E)
    have hK_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hfv_lim := hD_conv.firstVariation hY hYc
    refine tendsto_nhds_unique hfv_lim (tendsto_const_nhds.congr' ?_)
    filter_upwards [(by simpa using hs_χ_zero.mul_const (max K 1) : Tendsto (fun m ↦ s_χ m * max K 1) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U_pos)] with m hm
    change 0 = surfaceVarifoldFirstVariation (parabolicSurfaceVarifoldRescale u_inf (s_χ m) (C_lim l₀)) Y
    rw [surfaceVarifoldFirstVariation_parabolicSurfaceVarifoldRescale u_inf (s_χ m) (C_lim l₀) hY]
    symm
    refine mul_eq_zero_of_right _ (hC_stat l₀ _ (hY.comp ((contDiff_id.sub contDiff_const).const_smul (s_χ m)⁻¹))
      (hYc.comp_homeomorph ((Homeomorph.subRight u_inf).trans
        (Homeomorph.smulOfNeZero (s_χ m)⁻¹ (inv_ne_zero (hs_χ_pos m).ne')))) ?_)
    intro z hz
    have hpre := tsupport_comp_eq_preimage Y ((Homeomorph.subRight u_inf).trans
      (Homeomorph.smulOfNeZero (s_χ m)⁻¹ (inv_ne_zero (hs_χ_pos m).ne')))
    change z ∈ tsupport (Y ∘ ⇑((Homeomorph.subRight u_inf).trans
      (Homeomorph.smulOfNeZero (s_χ m)⁻¹ (inv_ne_zero (hs_χ_pos m).ne')))) at hz
    rw [hpre, mem_preimage] at hz
    have := mem_ball.mp (hK hz)
    rw [mem_ball, dist_eq_norm]
    rw [dist_zero_right] at this
    change ‖(s_χ m)⁻¹ • (z - u_inf)‖ < K at this
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_χ_pos m).le), inv_mul_lt_iff₀ (hs_χ_pos m)] at this
    calc ‖z - u_inf‖ < s_χ m * K := this
      _ ≤ s_χ m * max K 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hs_χ_pos m).le
      _ < R_U := hm
  -- `D_inf` has exact ball mass `π * ρ²` centered at `0` for all `ρ > 0`
  have hD_ball0 : ∀ ρ : ℝ, 0 < ρ → surfaceVarifoldMass D_inf (ball (0 : E) ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
    have hD_le_cb : ∀ ρ : ℝ, 0 < ρ → surfaceVarifoldMass D_inf (ball (0 : E) ρ) ≤ ENNReal.ofReal (Real.pi * ρ ^ 2) := by
      intro ρ hρ
      by_contra hgt
      push Not at hgt
      let _ : ∀ m, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D_seq (χ m))) :=
        fun m ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale u_inf (hs_χ_pos m) (C_lim l₀)
          isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have hfin_D0 : surfaceVarifoldMass D_inf (ball (0 : E) ρ) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
          (isCompact_closedBall (0 : E) ρ).measure_lt_top).ne
      obtain ⟨mid_r, hmid1, hmid2⟩ := exists_between (show Real.pi * ρ ^ 2 < (surfaceVarifoldMass D_inf (ball (0 : E) ρ)).toReal by
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin_D0).mp hgt)
      have hmid_lt : ENNReal.ofReal mid_r < surfaceVarifoldMass D_inf (ball (0 : E) ρ) :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [show 0 ≤ Real.pi * ρ ^ 2 by positivity]) hfin_D0).mpr hmid2
      have hmid_gt : ENNReal.ofReal (Real.pi * ρ ^ 2) < ENNReal.ofReal mid_r :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [show 0 ≤ Real.pi * ρ ^ 2 by positivity])).mpr hmid1
      have hev1 := eventually_measure_open_gt_of_vague_tendsto' hD_conv.surfaceVarifoldMass isOpen_ball hmid_lt
      have ht_m : Tendsto (fun m ↦ surfaceVarifoldMass (D_seq (χ m)) (ball (0 : E) ρ))
          atTop (𝓝 (ENNReal.ofReal (Real.pi * ρ ^ 2))) := by
        have ht1 := (hC_density_one u_inf hu_supp_C.1 (mem_ball_self hR_U_pos)).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hs_χ_zero.mul_const ρ)
            (Eventually.of_forall fun m ↦ mul_pos (hs_χ_pos m) hρ))
        have ht2 : Tendsto (fun m ↦ (surfaceVarifoldMass (C_lim l₀)).real (ball u_inf (s_χ m * ρ)) /
            (Real.pi * (s_χ m * ρ) ^ 2) * (Real.pi * ρ ^ 2))
            atTop (𝓝 (1 * (Real.pi * ρ ^ 2))) := ht1.mul_const (Real.pi * ρ ^ 2)
        rw [one_mul] at ht2
        refine (ENNReal.tendsto_ofReal ht2).congr fun m ↦ ?_
        rw [show D_seq (χ m) = parabolicSurfaceVarifoldRescale u_inf (s_χ m) (C_lim l₀) from rfl,
          surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball u_inf 0 (hs_χ_pos m)]
        simp only [smul_zero, add_zero]
        have hfin : surfaceVarifoldMass (C_lim l₀) (ball u_inf (s_χ m * ρ)) ≠ ⊤ :=
          let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass (C_lim l₀)
          (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
            (isCompact_closedBall u_inf (s_χ m * ρ)).measure_lt_top).ne
        rw [Measure.real, show ((surfaceVarifoldMass (C_lim l₀)) (ball u_inf (s_χ m * ρ))).toReal /
            (Real.pi * (s_χ m * ρ) ^ 2) * (Real.pi * ρ ^ 2) =
            (s_χ m)⁻¹ ^ 2 * ((surfaceVarifoldMass (C_lim l₀)) (ball u_inf (s_χ m * ρ))).toReal by
          field_simp [(hs_χ_pos m).ne', Real.pi_ne_zero, hρ.ne'],
          ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hfin]
      obtain ⟨m, hm1, hm2⟩ := (hev1.and (ht_m.eventually (gt_mem_nhds hmid_gt))).exists
      exact (lt_asymm hm1 hm2)
    have hD_ge_cb : ∀ ρ : ℝ, 0 < ρ → ENNReal.ofReal (Real.pi * ρ ^ 2) ≤ surfaceVarifoldMass D_inf (closedBall (0 : E) ρ) := by
      intro ρ hρ
      by_contra hlt
      push Not at hlt
      let _ : ∀ m, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D_seq (χ m))) :=
        fun m ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale u_inf (hs_χ_pos m) (C_lim l₀)
          isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have hfin_Dc : surfaceVarifoldMass D_inf (closedBall (0 : E) ρ) ≠ ⊤ :=
        (isCompact_closedBall (0 : E) ρ).measure_lt_top.ne
      obtain ⟨mid_r, hmid1, hmid2⟩ := exists_between (show (surfaceVarifoldMass D_inf (closedBall (0 : E) ρ)).toReal < Real.pi * ρ ^ 2 by
        exact (ENNReal.lt_ofReal_iff_toReal_lt hfin_Dc).mp hlt)
      have hmid_gt : surfaceVarifoldMass D_inf (closedBall (0 : E) ρ) < ENNReal.ofReal mid_r :=
        (ENNReal.lt_ofReal_iff_toReal_lt hfin_Dc).mpr hmid1
      have hmid_lt : ENNReal.ofReal mid_r < ENNReal.ofReal (Real.pi * ρ ^ 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hmid2
      have hev1 := eventually_measure_compact_lt_of_vague_tendsto hD_conv.surfaceVarifoldMass
        (isCompact_closedBall (0 : E) ρ) hmid_gt
      have ht_m : Tendsto (fun m ↦ surfaceVarifoldMass (D_seq (χ m)) (ball (0 : E) ρ))
          atTop (𝓝 (ENNReal.ofReal (Real.pi * ρ ^ 2))) := by
        have ht1 := (hC_density_one u_inf hu_supp_C.1 (mem_ball_self hR_U_pos)).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hs_χ_zero.mul_const ρ)
            (Eventually.of_forall fun m ↦ mul_pos (hs_χ_pos m) hρ))
        have ht2 : Tendsto (fun m ↦ (surfaceVarifoldMass (C_lim l₀)).real (ball u_inf (s_χ m * ρ)) /
            (Real.pi * (s_χ m * ρ) ^ 2) * (Real.pi * ρ ^ 2))
            atTop (𝓝 (1 * (Real.pi * ρ ^ 2))) := ht1.mul_const (Real.pi * ρ ^ 2)
        rw [one_mul] at ht2
        refine (ENNReal.tendsto_ofReal ht2).congr fun m ↦ ?_
        rw [show D_seq (χ m) = parabolicSurfaceVarifoldRescale u_inf (s_χ m) (C_lim l₀) from rfl,
          surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball u_inf 0 (hs_χ_pos m)]
        simp only [smul_zero, add_zero]
        have hfin : surfaceVarifoldMass (C_lim l₀) (ball u_inf (s_χ m * ρ)) ≠ ⊤ :=
          let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass (C_lim l₀)
          (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
            (isCompact_closedBall u_inf (s_χ m * ρ)).measure_lt_top).ne
        rw [Measure.real, show ((surfaceVarifoldMass (C_lim l₀)) (ball u_inf (s_χ m * ρ))).toReal /
            (Real.pi * (s_χ m * ρ) ^ 2) * (Real.pi * ρ ^ 2) =
            (s_χ m)⁻¹ ^ 2 * ((surfaceVarifoldMass (C_lim l₀)) (ball u_inf (s_χ m * ρ))).toReal by
          field_simp [(hs_χ_pos m).ne', Real.pi_ne_zero, hρ.ne'],
          ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hfin]
      obtain ⟨m, hm1, hm2⟩ := (hev1.and (ht_m.eventually (lt_mem_nhds hmid_lt))).exists
      exact (not_lt.mpr (measure_mono ball_subset_closedBall)) (hm1.trans hm2)
    intro ρ hρ
    refine le_antisymm (hD_le_cb ρ hρ) ?_
    have ht : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.pi * t ^ 2)) (𝓝[<] ρ)
        (𝓝 (ENNReal.ofReal (Real.pi * ρ ^ 2))) :=
      ENNReal.tendsto_ofReal (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).const_mul Real.pi)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hρ] with t ht_mem
    exact (hD_ge_cb t ht_mem.1).trans (measure_mono (closedBall_subset_ball ht_mem.2))
  have h0_supp_D : (0 : E) ∈ (surfaceVarifoldMass D_inf).support := by
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro ρ hρ
    rw [hD_ball0 ρ hρ]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  -- Uniform disk mass `π * R²` at every `y ∈ support(D_inf)` and every `R > 0`
  have hD_unif_disks : ∀ y ∈ (surfaceVarifoldMass D_inf).support, ∀ ρ : ℝ, 0 < ρ →
      surfaceVarifoldMass D_inf (ball y ρ) = ENNReal.ofReal ((Real.pi * ρ ^ 2) * 1) := by
    intro y hy ρ hρ
    rw [mul_one]
    have hD_cb_low : ∀ t : ℝ, 0 < t →
        ENNReal.ofReal (Real.pi * t ^ 2) ≤ surfaceVarifoldMass D_inf (closedBall y t) := by
      intro t ht
      by_contra hlt
      push Not at hlt
      let _ : ∀ m, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D_seq (χ m))) :=
        fun m ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale u_inf (hs_χ_pos m) (C_lim l₀)
          isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have ht_lo : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (Real.pi * (t - δ) ^ 2)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (Real.pi * t ^ 2))) := by
        have h : Tendsto (fun δ : ℝ ↦ Real.pi * (t - δ) ^ 2) (𝓝[>] 0) (𝓝 (Real.pi * t ^ 2)) := by
          have hsub : Tendsto (fun δ : ℝ ↦ t - δ) (𝓝[>] 0) (𝓝 (t - 0)) :=
            tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
          simpa using (hsub.pow 2).const_mul Real.pi
        exact ENNReal.tendsto_ofReal h
      obtain ⟨δ, ⟨hδ_pos, hδ_lt_t⟩, hδ_gt⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsGT ht) (ht_lo.eventually (lt_mem_nhds hlt))).exists
      have hev_up := eventually_measure_compact_lt_of_vague_tendsto hD_conv.surfaceVarifoldMass
        (isCompact_closedBall y t) hδ_gt
      have hpos_y : 0 < surfaceVarifoldMass D_inf (ball y δ) :=
        Metric.nhds_basis_ball.mem_measureSupport.mp hy δ hδ_pos
      have hev_y := eventually_measure_open_gt_of_vague_tendsto' hD_conv.surfaceVarifoldMass
        isOpen_ball hpos_y
      have hev_R := (by simpa using hs_χ_zero.mul_const (‖y‖ + t + 1) : Tendsto (fun m ↦ s_χ m * (‖y‖ + t + 1)) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U_pos)
      obtain ⟨m, hm_up, hm_y, hm_R⟩ := (hev_up.and (hev_y.and hev_R)).exists
      have hne_m : (ball y δ ∩ (surfaceVarifoldMass (D_seq (χ m))).support).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub : ball y δ ⊆ (surfaceVarifoldMass (D_seq (χ m))).supportᶜ :=
          fun z hz hz' ↦ Set.eq_empty_iff_forall_notMem.mp hempty z ⟨hz, hz'⟩
        have hzero : surfaceVarifoldMass (D_seq (χ m)) (ball y δ) = 0 :=
          measure_mono_null hsub Measure.measure_compl_support
        exact hm_y.ne' hzero
      obtain ⟨y_m, hym_ball, hym_supp⟩ := hne_m
      have hym_C : u_inf + s_χ m • y_m ∈ (surfaceVarifoldMass (C_lim l₀)).support := by
        rw [Measure.mem_support_iff_forall]
        intro U' hU'
        obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (u_inf + s_χ m • y_m)
          (mem_interior_iff_mem_nhds.mpr hU')
        have hp := Metric.nhds_basis_ball.mem_measureSupport.mp hym_supp
          ((s_χ m)⁻¹ * δ') (mul_pos (inv_pos.mpr (hs_χ_pos m)) hδ'_pos)
        rw [show D_seq (χ m) = parabolicSurfaceVarifoldRescale u_inf (s_χ m) (C_lim l₀) from rfl,
          surfaceVarifoldMass_parabolicRescale_apply u_inf (hs_χ_pos m) isOpen_ball.measurableSet] at hp
        have hsub' : (fun x : E ↦ (s_χ m)⁻¹ • (x - u_inf)) ⁻¹' ball y_m ((s_χ m)⁻¹ * δ') ⊆ U' := by
          intro x hx
          apply interior_subset; apply hδ'_sub
          rw [mem_preimage, mem_ball, dist_eq_norm] at hx
          rw [mem_ball, dist_eq_norm]
          have heq : x - (u_inf + s_χ m • y_m) = s_χ m • ((s_χ m)⁻¹ • (x - u_inf) - y_m) := by
            rw [smul_sub, smul_inv_smul₀ (hs_χ_pos m).ne']; abel
          rw [heq, norm_smul, Real.norm_of_nonneg (hs_χ_pos m).le]
          calc s_χ m * ‖(s_χ m)⁻¹ • (x - u_inf) - y_m‖ < s_χ m * ((s_χ m)⁻¹ * δ') :=
                mul_lt_mul_of_pos_left hx (hs_χ_pos m)
            _ = δ' := by field_simp [(hs_χ_pos m).ne']
        have hbp : 0 < surfaceVarifoldMass (C_lim l₀)
            ((fun x : E ↦ (s_χ m)⁻¹ • (x - u_inf)) ⁻¹' ball y_m ((s_χ m)⁻¹ * δ')) := by
          by_contra h0; simp [le_antisymm (not_lt.mp h0) bot_le] at hp
        exact hbp.trans_le (measure_mono hsub')
      have hym_sub_U : ball (u_inf + s_χ m • y_m) (s_χ m * (t - δ)) ⊆ U_res := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz ⊢
        have hym_n : ‖y_m‖ < ‖y‖ + δ := by
          have := mem_ball.mp hym_ball
          rw [dist_eq_norm] at this
          have := norm_add_le (y_m - y) y
          simpa using this.trans_lt (by linarith)
        have heq : z - u_inf = (z - (u_inf + s_χ m • y_m)) + s_χ m • y_m := by abel
        rw [heq]
        calc ‖(z - (u_inf + s_χ m • y_m)) + s_χ m • y_m‖
            ≤ ‖z - (u_inf + s_χ m • y_m)‖ + ‖s_χ m • y_m‖ := norm_add_le _ _
          _ < s_χ m * (t - δ) + s_χ m * (‖y‖ + δ) := by
              rw [norm_smul, Real.norm_of_nonneg (hs_χ_pos m).le]
              linarith [mul_lt_mul_of_pos_left hym_n (hs_χ_pos m)]
          _ = s_χ m * (‖y‖ + t) := by ring
          _ ≤ s_χ m * (‖y‖ + t + 1) := mul_le_mul_of_nonneg_left (by linarith) (hs_χ_pos m).le
          _ < R_U := hm_R
      have hC_low_m := hC_supp_low l₀ (u_inf + s_χ m • y_m) hym_C
        (hym_sub_U (mem_ball_self (mul_pos (hs_χ_pos m) (by linarith [hδ_lt_t]))))
        (s_χ m * (t - δ)) (mul_pos (hs_χ_pos m) (by linarith [hδ_lt_t])) hym_sub_U
      have hD_low_m : ENNReal.ofReal (Real.pi * (t - δ) ^ 2) ≤
          surfaceVarifoldMass (D_seq (χ m)) (ball y_m (t - δ)) := by
        rw [show D_seq (χ m) = parabolicSurfaceVarifoldRescale u_inf (s_χ m) (C_lim l₀) from rfl,
          surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball u_inf y_m (hs_χ_pos m)]
        calc ENNReal.ofReal (Real.pi * (t - δ) ^ 2)
            = ENNReal.ofReal ((s_χ m)⁻¹ ^ 2) * ENNReal.ofReal (Real.pi * (s_χ m * (t - δ)) ^ 2) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; field_simp [(hs_χ_pos m).ne']
          _ ≤ ENNReal.ofReal ((s_χ m)⁻¹ ^ 2) *
                surfaceVarifoldMass (C_lim l₀) (ball (u_inf + s_χ m • y_m) (s_χ m * (t - δ))) :=
              mul_le_mul_of_nonneg_left hC_low_m bot_le
      have hsub_cb : ball y_m (t - δ) ⊆ closedBall y t := fun z hz ↦ by
        rw [mem_closedBall]; rw [mem_ball] at hz hym_ball
        linarith [dist_triangle z y_m y]
      have hcontra := (hD_low_m.trans (measure_mono hsub_cb)).trans_lt hm_up
      exact lt_irrefl _ hcontra
    have hD_low : ENNReal.ofReal (Real.pi * ρ ^ 2) ≤ surfaceVarifoldMass D_inf (ball y ρ) := by
      have ht : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.pi * t ^ 2)) (𝓝[<] ρ)
          (𝓝 (ENNReal.ofReal (Real.pi * ρ ^ 2))) :=
        ENNReal.tendsto_ofReal (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).const_mul Real.pi)
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT hρ] with t ht_mem
      exact (hD_cb_low t ht_mem.1).trans (measure_mono (closedBall_subset_ball ht_mem.2))
    have hD_hi : surfaceVarifoldMass D_inf (ball y ρ) ≤ ENNReal.ofReal (Real.pi * ρ ^ 2) := by
      have hfin_y : surfaceVarifoldMass D_inf (ball y ρ) ≠ ⊤ :=
        let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass D_inf
        (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
          (isCompact_closedBall y ρ).measure_lt_top).ne
      have hratio_le : ∀ T : ℝ, ρ < T →
          (surfaceVarifoldMass D_inf).real (ball y ρ) / (Real.pi * ρ ^ 2) ≤
            (T + ‖y‖ + 1) ^ 2 / T ^ 2 := by
        intro T hT
        have hT_pos : 0 < T := hρ.trans hT
        have hball_le_0 : (surfaceVarifoldMass D_inf).real (ball y T) ≤ Real.pi * (T + ‖y‖ + 1) ^ 2 := by
          have hsub : ball y T ⊆ ball (0 : E) (T + ‖y‖ + 1) := fun z hz ↦ by
            rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hz
            have := norm_add_le (z - y) y
            simpa using this.trans_lt (by linarith)
          have hle := (measure_mono hsub).trans (hD_ball0 (T + ‖y‖ + 1) (by positivity)).le
          rw [Measure.real]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
        -- Compare `ball y ρ` to `ball y T` via `hC_mono` passed to the limit
        by_contra hbad
        push Not at hbad
        let _ : ∀ m, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D_seq (χ m))) :=
          fun m ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale u_inf (hs_χ_pos m) (C_lim l₀)
            isFiniteMeasureOnCompacts_surfaceVarifoldMass _
        let a_val : ℝ := (surfaceVarifoldMass D_inf).real (ball y ρ) / (Real.pi * ρ ^ 2)
        let b_val : ℝ := (T + ‖y‖ + 1) ^ 2 / T ^ 2
        let mid : ℝ := (a_val + b_val) / 2
        have ha_gt : mid < a_val := by dsimp only [mid]; linarith
        have hb_lt : b_val < mid := by dsimp only [mid]; linarith
        have h1_lt : ENNReal.ofReal (mid * (Real.pi * ρ ^ 2)) < surfaceVarifoldMass D_inf (ball y ρ) := by
          rw [← ENNReal.ofReal_toReal hfin_y]
          exact (ENNReal.ofReal_lt_ofReal_iff (by
            have : 0 < a_val := lt_of_le_of_lt (by positivity) hbad
            exact (div_pos_iff_of_pos_right (by positivity [hρ])).mp this)).mpr (by
            have heq : mid * (Real.pi * ρ ^ 2) < a_val * (Real.pi * ρ ^ 2) :=
              mul_lt_mul_of_pos_right ha_gt (by positivity [hρ])
            have ha_eq : a_val * (Real.pi * ρ ^ 2) = (surfaceVarifoldMass D_inf).real (ball y ρ) := by
              dsimp only [a_val]; field_simp [Real.pi_ne_zero, hρ.ne']
            rwa [ha_eq, Measure.real] at heq)
        have h2_gt : surfaceVarifoldMass D_inf (closedBall y T) < ENNReal.ofReal (mid * (Real.pi * T ^ 2)) := by
          have hsub : closedBall y T ⊆ ball (0 : E) (T + ‖y‖ + 1) := fun z hz ↦ by
            rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_eq_norm] at hz
            have := norm_add_le (z - y) y
            simpa using this.trans_lt (by linarith)
          refine (measure_mono hsub).trans_lt ?_
          rw [hD_ball0 (T + ‖y‖ + 1) (by positivity)]
          refine (ENNReal.ofReal_lt_ofReal_iff (by
            have : 0 < b_val := by positivity [hT_pos]
            positivity)).mpr ?_
          have := mul_lt_mul_of_pos_right hb_lt (by positivity [hT_pos] : 0 < Real.pi * T ^ 2)
          have hb_eq : b_val * (Real.pi * T ^ 2) = Real.pi * (T + ‖y‖ + 1) ^ 2 := by
            dsimp only [b_val]; field_simp [Real.pi_ne_zero, hT_pos.ne']
          linarith
        have hev1 := eventually_measure_open_gt_of_vague_tendsto' hD_conv.surfaceVarifoldMass isOpen_ball h1_lt
        have hev2 := eventually_measure_compact_lt_of_vague_tendsto hD_conv.surfaceVarifoldMass
          (isCompact_closedBall y T) h2_gt
        have hev_R := (by simpa using hs_χ_zero.mul_const (‖y‖ + T + 1) : Tendsto (fun m ↦ s_χ m * (‖y‖ + T + 1)) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U_pos)
        obtain ⟨m, hm1, hm2, hm_R⟩ := (hev1.and (hev2.and hev_R)).exists
        have hsub_C : ball (u_inf + s_χ m • y) (s_χ m * T) ⊆ U_res := by
          intro z hz
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have heq : z - u_inf = (z - (u_inf + s_χ m • y)) + s_χ m • y := by abel
          rw [heq]
          calc ‖(z - (u_inf + s_χ m • y)) + s_χ m • y‖
              ≤ ‖z - (u_inf + s_χ m • y)‖ + ‖s_χ m • y‖ := norm_add_le _ _
            _ < s_χ m * T + s_χ m * ‖y‖ := by
                rw [norm_smul, Real.norm_of_nonneg (hs_χ_pos m).le]; linarith
            _ ≤ s_χ m * (‖y‖ + T + 1) := by nlinarith [hs_χ_pos m]
            _ < R_U := hm_R
        have hmono_m := hC_mono l₀ (u_inf + s_χ m • y)
          (hsub_C (mem_ball_self (mul_pos (hs_χ_pos m) hT_pos))) (s_χ m * T) hsub_C
          (s_χ m * ρ) (s_χ m * T) (mul_pos (hs_χ_pos m) hρ)
          (mul_lt_mul_of_pos_left hT (hs_χ_pos m)) le_rfl
        have hresc_eq : ∀ t : ℝ, 0 < t →
            (surfaceVarifoldMass (C_lim l₀)).real (ball (u_inf + s_χ m • y) (s_χ m * t)) /
              (Real.pi * (s_χ m * t) ^ 2) =
            (surfaceVarifoldMass (D_seq (χ m))).real (ball y t) / (Real.pi * t ^ 2) := by
          intro t _
          rw [show D_seq (χ m) = parabolicSurfaceVarifoldRescale u_inf (s_χ m) (C_lim l₀) from rfl,
            Measure.real, Measure.real,
            surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball u_inf y (hs_χ_pos m),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
          field_simp [(hs_χ_pos m).ne', Real.pi_ne_zero]
        rw [hresc_eq ρ hρ, hresc_eq T hT_pos] at hmono_m
        have hfin_m1 : surfaceVarifoldMass (D_seq (χ m)) (ball y ρ) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
            (isCompact_closedBall y ρ).measure_lt_top).ne
        have hfin_m2 : surfaceVarifoldMass (D_seq (χ m)) (closedBall y T) ≠ ⊤ :=
          (isCompact_closedBall y T).measure_lt_top.ne
        have hgt_m : mid < (surfaceVarifoldMass (D_seq (χ m))).real (ball y ρ) / (Real.pi * ρ ^ 2) := by
          rw [lt_div_iff₀ (by positivity [hρ]), Measure.real]
          exact (ENNReal.ofReal_lt_iff_lt_toReal (by
            have : 0 < b_val := by positivity [hT_pos]
            positivity) hfin_m1).mp hm1
        have hlt_m : (surfaceVarifoldMass (D_seq (χ m))).real (ball y T) / (Real.pi * T ^ 2) < mid := by
          rw [div_lt_iff₀ (by positivity [hT_pos])]
          have h1 := (ENNReal.lt_ofReal_iff_toReal_lt hfin_m2).mp hm2
          have h2 := measureReal_mono (ball_subset_closedBall (x := y) (ε := T)) hfin_m2
          exact lt_of_le_of_lt h2 h1
        linarith
      have ht_rhs : Tendsto (fun T : ℝ ↦ (T + ‖y‖ + 1) ^ 2 / T ^ 2) atTop (𝓝 1) := by
        have h1 : Tendsto (fun T : ℝ ↦ (1 + (‖y‖ + 1) / T) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow 2
        rw [add_zero, one_pow] at h1
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
        field_simp [hT.ne']; ring
      have hle_one : (surfaceVarifoldMass D_inf).real (ball y ρ) / (Real.pi * ρ ^ 2) ≤ 1 :=
        ge_of_tendsto ht_rhs (Filter.eventually_gt_atTop ρ |>.mono fun T hT ↦ hratio_le T hT)
      rw [div_le_one (by positivity [hρ]), Measure.real] at hle_one
      exact (ENNReal.ofReal_toReal hfin_y) ▸ ENNReal.ofReal_le_ofReal hle_one
    exact le_antisymm hD_hi hD_low
  -- Uniform disk rigidity: `D_inf = P_star.markedArea`
  obtain ⟨P_star, hD_eq, hD_supp⟩ :=
    hD_stat.eq_markedArea_of_uniform_disks h0_supp_D zero_lt_one hD_unif_disks
  rw [ENNReal.ofReal_one, one_smul] at hD_eq
  -- Show `P_star ∈ F₀` so `P_star.val u_inf = u_inf`
  have hP_star_mem : P_star ∈ F₀ := by
    by_contra hnot
    obtain ⟨z_test, hz_in_P, hz_not_F₀⟩ := exists_mem_plane_notMem_finset P_star F₀ hnot
    have hcl_F₀ : IsClosed (⋃ P ∈ F₀, {z : E | P.val z = z}) :=
      F₀.finite_toSet.isClosed_biUnion fun P _ ↦ isClosed_eq P.val.continuous continuous_id
    have hz_not_union : z_test ∉ ⋃ P ∈ F₀, {z : E | P.val z = z} := by
      simp only [mem_iUnion, mem_ofPred_eq, not_exists]
      exact hz_not_F₀
    obtain ⟨δ_z, hδ_z_pos, hδ_z_disj⟩ := Metric.isOpen_iff.mp hcl_F₀.isOpen_compl z_test hz_not_union
    have hD_pos : 0 < surfaceVarifoldMass D_inf (ball z_test (δ_z / 2)) :=
      Metric.nhds_basis_ball.mem_measureSupport.mp (hD_supp ▸ hz_in_P) (δ_z / 2) (half_pos hδ_z_pos)

    let _ : ∀ m, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D_seq (χ m))) :=
      fun m ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale u_inf (hs_χ_pos m) (C_lim l₀)
        isFiniteMeasureOnCompacts_surfaceVarifoldMass _
    have hev_pos := eventually_measure_open_gt_of_vague_tendsto' hD_conv.surfaceVarifoldMass
      isOpen_ball hD_pos
    -- For small `s_χ m`, `ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2))` is disjoint from ALL `P ∈ F_pl`!
    have hev_disj_F : ∀ P ∈ F_pl, ∀ᶠ m in atTop,
        Disjoint (ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2))) {z : E | P.val z = z} := by
      intro P hP
      by_cases hPu : P.val u_inf = u_inf
      · have hPF₀ : P ∈ F₀ := Finset.mem_filter.mpr ⟨hP, hPu⟩
        refine Eventually.of_forall fun m ↦ Set.disjoint_left.mpr fun z hz hPz ↦ ?_
        have hres_mem : (s_χ m)⁻¹ • (z - u_inf) ∈ ball z_test (δ_z / 2) := by
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have heq : (s_χ m)⁻¹ • (z - u_inf) - z_test = (s_χ m)⁻¹ • (z - (u_inf + s_χ m • z_test)) := by
            rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ (hs_χ_pos m).ne']; abel
          rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_χ_pos m).le)]
          calc (s_χ m)⁻¹ * ‖z - (u_inf + s_χ m • z_test)‖ < (s_χ m)⁻¹ * (s_χ m * (δ_z / 2)) :=
                mul_lt_mul_of_pos_left hz (inv_pos.mpr (hs_χ_pos m))
            _ = δ_z / 2 := by field_simp [(hs_χ_pos m).ne']
        have hPres : P.val ((s_χ m)⁻¹ • (z - u_inf)) = (s_χ m)⁻¹ • (z - u_inf) := by
          rw [map_smul, map_sub, hPz, hPu]
        have hbad := hδ_z_disj (ball_subset_ball (by linarith) hres_mem)
        exact hbad (mem_iUnion₂.mpr ⟨P, hPF₀, hPres⟩)
      · have hu_not_P : u_inf ∉ {z : E | P.val z = z} := hPu
        obtain ⟨ε_P, hε_P_pos, hε_P_sub⟩ := Metric.isOpen_iff.mp
          (isClosed_eq P.val.continuous continuous_id).isOpen_compl u_inf hu_not_P
        filter_upwards [(by simpa using hs_χ_zero.mul_const (‖z_test‖ + δ_z / 2) : Tendsto (fun m ↦ s_χ m * (‖z_test‖ + δ_z / 2)) atTop (𝓝 0)).eventually (gt_mem_nhds hε_P_pos)] with m hm
        refine Set.disjoint_left.mpr fun z hz hPz ↦ hε_P_sub ?_ hPz
        rw [mem_ball, dist_eq_norm] at hz ⊢
        have heq : z - u_inf = (z - (u_inf + s_χ m • z_test)) + s_χ m • z_test := by abel
        rw [heq]
        calc ‖(z - (u_inf + s_χ m • z_test)) + s_χ m • z_test‖
            ≤ ‖z - (u_inf + s_χ m • z_test)‖ + ‖s_χ m • z_test‖ := norm_add_le _ _
          _ < s_χ m * (δ_z / 2) + s_χ m * ‖z_test‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hs_χ_pos m).le]; linarith
          _ = s_χ m * (‖z_test‖ + δ_z / 2) := by ring
          _ < ε_P := hm
    have hev_U : ∀ᶠ m in atTop, ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2)) ⊆ U_res := by
      filter_upwards [(by simpa using hs_χ_zero.mul_const (‖z_test‖ + δ_z / 2) : Tendsto (fun m ↦ s_χ m * (‖z_test‖ + δ_z / 2)) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U_pos)] with m hm z hz
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have heq : z - u_inf = (z - (u_inf + s_χ m • z_test)) + s_χ m • z_test := by abel
      rw [heq]
      calc ‖(z - (u_inf + s_χ m • z_test)) + s_χ m • z_test‖
          ≤ ‖z - (u_inf + s_χ m • z_test)‖ + ‖s_χ m • z_test‖ := norm_add_le _ _
        _ < s_χ m * (δ_z / 2) + s_χ m * ‖z_test‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hs_χ_pos m).le]; linarith
        _ = s_χ m * (‖z_test‖ + δ_z / 2) := by ring
        _ < R_U := hm
    obtain ⟨m, hm_pos, hm_disj, hm_U⟩ :=
      (hev_pos.and ((Filter.eventually_all_finset F_pl).mpr hev_disj_F |>.and hev_U)).exists
    have hCW_zero : surfaceVarifoldMass C_W (ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2))) = 0 := by
      rw [hCW_eq, surfaceVarifoldMass_sum_markedArea, sum_apply]
      refine Finset.sum_eq_zero fun P hP ↦ ?_
      have hzero_P : P.area (ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2))) = 0 := by
        rw [SurfacePlane.area, Measure.restrict_apply isOpen_ball.measurableSet, (hm_disj P hP).inter_eq, measure_empty]
      simp [hzero_P]
    have hC_le_CW : surfaceVarifoldMass (C_lim l₀) (ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2))) ≤
        surfaceVarifoldMass C_W (ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2))) := by
      simp only [surfaceVarifoldMass, Measure.map_apply continuous_fst.measurable isOpen_ball.measurableSet]
      have h1 := congrArg (fun ν : Measure (SurfaceVarifoldPoint E) ↦
        ν (Prod.fst ⁻¹' ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2)))) hsum_eq
      rw [Measure.restrict_apply (continuous_fst.measurable isOpen_ball.measurableSet),
        Set.inter_eq_left.mpr (preimage_mono hm_U)] at h1
      rw [h1, sum_apply]
      calc C_lim l₀ (Prod.fst ⁻¹' ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2)))
          = (C_lim l₀).restrict (Prod.fst ⁻¹' U_res)
              (Prod.fst ⁻¹' ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2))) := by
            rw [Measure.restrict_apply (continuous_fst.measurable isOpen_ball.measurableSet),
              Set.inter_eq_left.mpr (preimage_mono hm_U)]
        _ ≤ ∑ l : Fin m_u, (C_lim l).restrict (Prod.fst ⁻¹' U_res)
              (Prod.fst ⁻¹' ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2))) :=
            Finset.single_le_sum (f := fun l : Fin m_u ↦ (C_lim l).restrict (Prod.fst ⁻¹' U_res) (Prod.fst ⁻¹' ball (u_inf + s_χ m • z_test) (s_χ m * (δ_z / 2)))) (fun _ _ ↦ bot_le) (Finset.mem_univ l₀)
    have hD_zero : surfaceVarifoldMass (D_seq (χ m)) (ball z_test (δ_z / 2)) = 0 := by
      rw [show D_seq (χ m) = parabolicSurfaceVarifoldRescale u_inf (s_χ m) (C_lim l₀) from rfl,
        surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball u_inf z_test (hs_χ_pos m)]
      have h0 := le_antisymm (hC_le_CW.trans hCW_zero.le) bot_le
      simp [h0]
    exact hm_pos.ne' hD_zero
  have hP_u : P_star.val u_inf = u_inf := (Finset.mem_filter.mp hP_star_mem).2
  -- 8E: Portmanteau flatness transfer `P_star → C_lim l₀ → V₂ n l₀` and contradiction!
  obtain ⟨L_star, hL_star_dim, hL_star_eq⟩ := P_star.property
  let δ_f : ℝ := 1 / 16384
  have hδ_f_pos : 0 < δ_f := by positivity
  let K_flat : Set E := {w ∈ closedBall (0 : E) 2 | δ_f ≤ ‖L_starᗮ.starProjection w‖}
  have hK_flat_comp : IsCompact K_flat :=
    (isCompact_closedBall (0 : E) 2).inter_right
      (isClosed_le continuous_const (L_starᗮ.starProjection.continuous.norm))
  have hK_flat_disj : Disjoint K_flat (surfaceVarifoldMass D_inf).support := by
    refine Set.disjoint_left.mpr fun w hw hsupp ↦ ?_
    rw [hD_supp, ← hL_star_eq] at hsupp
    have hproj0 : L_starᗮ.starProjection w = 0 := by
      have hw_L : w ∈ L_star := Submodule.starProjection_eq_self_iff.mp hsupp
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hw_L, sub_self]
    have hw2 := hw.2
    rw [hproj0, norm_zero] at hw2
    linarith
  have hev_flat_D : ∀ᶠ m in atTop,
      surfaceVarifoldMass (D_seq (χ m)) K_flat < ENNReal.ofReal (Real.pi * δ_f ^ 2) := by
    let _ : ∀ m, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D_seq (χ m))) :=
      fun m ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale u_inf (hs_χ_pos m) (C_lim l₀)
        isFiniteMeasureOnCompacts_surfaceVarifoldMass _
    have ht0 := vague_tendsto_zero_of_isCompact_disjoint_support hD_conv.surfaceVarifoldMass
      hK_flat_comp hK_flat_disj
    exact ht0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨m₀, hm₀_flat, hm₀_s⟩ :=
    (hev_flat_D.and (hs_χ_zero.eventually (gt_mem_nhds (show 0 < R_U / 4 by linarith)))).exists
  let s_0 : ℝ := s_χ m₀
  have hs_0_pos : 0 < s_0 := hs_χ_pos m₀
  have hs_0_lt : s_0 < R_U / 4 := hm₀_s
  let δ_g : ℝ := (1 / 8192 : ℝ) * s_0
  have hδ_g_pos : 0 < δ_g := by positivity
  -- Flatness on `C_lim l₀ ∩ closedBall u_inf s_0`
  have hflat_C : ∀ w ∈ (surfaceVarifoldMass (C_lim l₀)).support, w ∈ closedBall u_inf s_0 →
      ‖L_starᗮ.starProjection (w - u_inf)‖ < δ_g := by
    intro w hw_supp hw_cb
    by_contra hbad
    push Not at hbad
    let w_res : E := s_0⁻¹ • (w - u_inf)
    have hw_res_n : ‖w_res‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_0_pos.le)]
      have h1 := mem_closedBall.mp hw_cb
      rw [dist_eq_norm] at h1
      calc s_0⁻¹ * ‖w - u_inf‖ ≤ s_0⁻¹ * s_0 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs_0_pos.le)
        _ = 1 := inv_mul_cancel₀ hs_0_pos.ne'
    have hball_sub_K : ball w_res δ_f ⊆ K_flat := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right]
        have := norm_add_le (z - w_res) w_res
        simpa [δ_f] using this.trans (by dsimp only [δ_f] at hz; linarith)
      · have hproj_w : 2 * δ_f ≤ ‖L_starᗮ.starProjection w_res‖ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_0_pos.le)]
          calc 2 * δ_f = s_0⁻¹ * δ_g := by dsimp only [δ_f, δ_g]; field_simp [hs_0_pos.ne']; ring
            _ ≤ s_0⁻¹ * ‖L_starᗮ.starProjection (w - u_inf)‖ :=
                mul_le_mul_of_nonneg_left hbad (inv_nonneg.mpr hs_0_pos.le)
        have hlip : ‖L_starᗮ.starProjection (z - w_res)‖ ≤ ‖z - w_res‖ :=
          L_starᗮ.norm_starProjection_apply_le _
        have htri := norm_sub_norm_le (L_starᗮ.starProjection w_res) (L_starᗮ.starProjection (w_res - z))
        have heq : L_starᗮ.starProjection w_res - L_starᗮ.starProjection (w_res - z) =
            L_starᗮ.starProjection z := by rw [← map_sub]; congr 1; abel
        rw [heq] at htri
        have hsym : ‖L_starᗮ.starProjection (w_res - z)‖ = ‖L_starᗮ.starProjection (z - w_res)‖ := by
          rw [show w_res - z = -(z - w_res) by abel, map_neg, norm_neg]
        linarith
    have hw_sub_U : ball w (s_0 * δ_f) ⊆ U_res := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have h1 := mem_closedBall.mp hw_cb
      rw [dist_eq_norm] at h1
      have := norm_add_le (z - w) (w - u_inf)
      rw [show z - w + (w - u_inf) = z - u_inf by abel] at this
      dsimp only [δ_f] at hz; linarith
    have hlow_C := hC_supp_low l₀ w hw_supp (hw_sub_U (mem_ball_self (mul_pos hs_0_pos hδ_f_pos)))
      (s_0 * δ_f) (mul_pos hs_0_pos hδ_f_pos) hw_sub_U
    have hlow_D : ENNReal.ofReal (Real.pi * δ_f ^ 2) ≤ surfaceVarifoldMass (D_seq (χ m₀)) (ball w_res δ_f) := by
      rw [show D_seq (χ m₀) = parabolicSurfaceVarifoldRescale u_inf s_0 (C_lim l₀) from rfl,
        surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball u_inf w_res hs_0_pos,
        show u_inf + s_0 • w_res = w by dsimp only [w_res]; rw [smul_inv_smul₀ hs_0_pos.ne', add_sub_cancel]]
      calc ENNReal.ofReal (Real.pi * δ_f ^ 2)
          = ENNReal.ofReal (s_0⁻¹ ^ 2) * ENNReal.ofReal (Real.pi * (s_0 * δ_f) ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; field_simp [hs_0_pos.ne']
        _ ≤ ENNReal.ofReal (s_0⁻¹ ^ 2) * surfaceVarifoldMass (C_lim l₀) (ball w (s_0 * δ_f)) :=
            mul_le_mul_of_nonneg_left hlow_C bot_le
    exact not_lt.mpr (hlow_D.trans (measure_mono hball_sub_K)) hm₀_flat
  -- Transfer flatness from `C_lim l₀` to `V₂ n l₀` at radius `ρ_n := (s_0 / 2) * r₂ n`
  let K_1 : Set E := {w ∈ closedBall u_inf s_0 | δ_g ≤ ‖L_starᗮ.starProjection (w - u_inf)‖}
  have hK_1_comp : IsCompact K_1 :=
    (isCompact_closedBall u_inf s_0).inter_right
      (isClosed_le continuous_const ((L_starᗮ.starProjection.continuous.comp
        (continuous_id.sub continuous_const)).norm))
  have hK_1_disj : Disjoint K_1 (surfaceVarifoldMass (C_lim l₀)).support :=
    Set.disjoint_left.mpr fun w hw hsupp ↦ not_lt.mpr hw.2 (hflat_C w hsupp hw.1)
  have hev_K1 : ∀ᶠ n in atTop,
      surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l₀)) K_1 <
        ENNReal.ofReal ((Real.pi / 2) * δ_g ^ 2) := by
    let _ : ∀ n, (V₂ n l₀).Regular := fun n ↦ (hsum₁ (ψ n)).1 l₀
    let _ : ∀ n, IsFiniteMeasureOnCompacts
        (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l₀))) :=
      fun n ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr₂_pos n) (V₂ n l₀)
        isFiniteMeasureOnCompacts_surfaceVarifoldMass _
    exact (vague_tendsto_zero_of_isCompact_disjoint_support (hC_conv l₀).surfaceVarifoldMass
      hK_1_comp hK_1_disj).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  have hev_x'₂_close : ∀ᶠ n in atTop, ‖(r₂ n)⁻¹ • (x'₂ n - q) - u_inf‖ < δ_g :=
    (hx'₂_tend.eventually (Metric.ball_mem_nhds u_inf hδ_g_pos)).mono fun _ h ↦ by simpa [mem_ball, dist_eq_norm] using h
  have hev_exp_half : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) < 1 / Real.exp (((‖q + r₂ n • u_inf‖ + 1) / 2) * (r₂ n * s_0)) := by
    have h1 : Tendsto (fun n ↦ ‖q + r₂ n • u_inf‖) atTop (𝓝 ‖q‖) := by
      have := ((tendsto_const_nhds (x := q)).add (hr₂_zero.smul (tendsto_const_nhds (x := u_inf)))).norm
      simpa using this
    have h2 : Tendsto (fun n ↦ 1 / Real.exp (((‖q + r₂ n • u_inf‖ + 1) / 2) * (r₂ n * s_0)))
        atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div (((h1.add_const 1).div_const 2).mul
        (hr₂_zero.mul_const s_0)).rexp (Real.exp_pos _).ne'
      simpa [Pi.div_def] using h
    exact h2.eventually (lt_mem_nhds (by norm_num))
  have hev_r_small : ∀ᶠ n in atTop, r₂ n * R_U < 1 :=
    (by simpa using hr₂_zero.mul_const R_U : Tendsto (fun n ↦ r₂ n * R_U) atTop (𝓝 0)).eventually (gt_mem_nhds (by norm_num))
  have hev_dist_u : ∀ᶠ n in atTop, ‖u (N₀ + φ_l (ψ n)) - u_inf‖ < 1 / 16 :=
    (((hu_tend.comp hshift).comp (hφ_l_mono.comp hψ_mono).tendsto_atTop).eventually
      (Metric.ball_mem_nhds u_inf (by norm_num : (0 : ℝ) < 1 / 16))).mono fun _ h ↦ by
        simpa [mem_ball, dist_eq_norm] using h
  have hev_dr : ∀ᶠ n in atTop,
      (‖q‖ + 2) * ((s_0 / 2) * r₂ n) ≤ (1 / 8192 : ℝ) ^ 3 * (1 / 512 : ℝ) / 32 := by
    have ht : Tendsto (fun n ↦ (‖q‖ + 2) * ((s_0 / 2) * r₂ n)) atTop (𝓝 0) := by
      have := (hr₂_zero.const_mul (s_0 / 2)).const_mul (‖q‖ + 2)
      simpa using this
    exact (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 8192 : ℝ) ^ 3 * (1 / 512 : ℝ) / 32))).mono
      fun _ h ↦ h.le
  have hev_x_norm : ∀ᶠ n in atTop, ‖x'₂ n‖ + s_0 * r₂ n ≤ ‖q‖ + 2 := by
    have hx'₂_q : Tendsto x'₂ atTop (𝓝 q) := by
      have h1 : Tendsto (fun n ↦ q + r₂ n • ((r₂ n)⁻¹ • (x'₂ n - q))) atTop (𝓝 q) := by
        have := (tendsto_const_nhds (x := q)).add (hr₂_zero.smul hx'₂_tend)
        simpa using this
      exact h1.congr fun n ↦ by rw [smul_inv_smul₀ (hr₂_pos n).ne', add_sub_cancel]
    have ht : Tendsto (fun n ↦ ‖x'₂ n‖ + s_0 * r₂ n) atTop (𝓝 ‖q‖) := by
      have := hx'₂_q.norm.add (hr₂_zero.const_mul s_0)
      simpa using this
    exact (ht.eventually (gt_mem_nhds (by linarith : ‖q‖ < ‖q‖ + 2))).mono fun _ h ↦ h.le
  obtain ⟨n, hn_K1, hn_x'₂, hn_exp, hn_r, hn_dist_u, hn_dr, hn_x_norm⟩ :=
    (hev_K1.and (hev_x'₂_close.and (hev_exp_half.and (hev_r_small.and
      (hev_dist_u.and (hev_dr.and hev_x_norm)))))).exists
  let ρ_n : ℝ := (s_0 / 2) * r₂ n
  have hρ_n_pos : 0 < ρ_n := mul_pos (half_pos hs_0_pos) (hr₂_pos n)
  have hflat_n : ∀ z ∈ (surfaceVarifoldMass (V₂ n l₀)).support, z ∈ ball (x'₂ n) ρ_n →
      ‖L_starᗮ.starProjection (z - x'₂ n)‖ ≤ (1 / 512 : ℝ) * ρ_n := by
    intro z hz_supp hz_ball
    by_contra hbad
    push Not at hbad
    let z_res : E := (r₂ n)⁻¹ • (z - q)
    let x_res : E := (r₂ n)⁻¹ • (x'₂ n - q)
    have hz_x : ‖z_res - x_res‖ < s_0 / 2 := by
      have heq : z_res - x_res = (r₂ n)⁻¹ • (z - x'₂ n) := by
        dsimp only [z_res, x_res]; rw [← smul_sub]; congr 1; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₂_pos n).le)]
      have h1 := mem_ball.mp hz_ball
      rw [dist_eq_norm] at h1
      calc (r₂ n)⁻¹ * ‖z - x'₂ n‖ < (r₂ n)⁻¹ * ρ_n := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (hr₂_pos n))
        _ = s_0 / 2 := by dsimp only [ρ_n]; field_simp [(hr₂_pos n).ne']
    have hball_sub_K1 : ball z_res δ_g ⊆ K_1 := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        have heq : w - u_inf = (w - z_res) + (z_res - x_res) + (x_res - u_inf) := by abel
        rw [heq]
        calc ‖(w - z_res) + (z_res - x_res) + (x_res - u_inf)‖
            ≤ ‖w - z_res‖ + ‖z_res - x_res‖ + ‖x_res - u_inf‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
          _ ≤ δ_g + s_0 / 2 + δ_g := by linarith
          _ ≤ s_0 := by dsimp only [δ_g]; linarith
      · have hproj_zx : 4 * δ_g < ‖L_starᗮ.starProjection (z_res - x_res)‖ := by
          have heq : z_res - x_res = (r₂ n)⁻¹ • (z - x'₂ n) := by
            dsimp only [z_res, x_res]; rw [← smul_sub]; congr 1; abel
          rw [heq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₂_pos n).le)]
          calc 4 * δ_g = (r₂ n)⁻¹ * ((1 / 1024 : ℝ) * ρ_n) := by
                dsimp only [δ_g, ρ_n]; field_simp [(hr₂_pos n).ne']; ring
            _ < (r₂ n)⁻¹ * ‖L_starᗮ.starProjection (z - x'₂ n)‖ :=
                mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (hr₂_pos n))
        have hproj_xu : ‖L_starᗮ.starProjection (x_res - u_inf)‖ ≤ δ_g :=
          (L_starᗮ.norm_starProjection_apply_le _).trans hn_x'₂.le
        have hproj_wz : ‖L_starᗮ.starProjection (w - z_res)‖ ≤ δ_g :=
          (L_starᗮ.norm_starProjection_apply_le _).trans hw.le
        have heq : z_res - x_res = (w - u_inf) - (w - z_res) - (x_res - u_inf) := by abel
        have htri : ‖L_starᗮ.starProjection (z_res - x_res)‖ ≤
            ‖L_starᗮ.starProjection (w - u_inf)‖ + ‖L_starᗮ.starProjection (w - z_res)‖ +
            ‖L_starᗮ.starProjection (x_res - u_inf)‖ := by
          rw [heq, map_sub, map_sub]
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        linarith
    have hball_sub_U : ball z (r₂ n * δ_g) ⊆ ball (q + r₂ n • u_inf) (r₂ n * R_U) := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have heq : w - (q + r₂ n • u_inf) = (w - z) + r₂ n • ((z_res - x_res) + (x_res - u_inf)) := by
        dsimp only [z_res, x_res]
        rw [show (r₂ n)⁻¹ • (z - q) - (r₂ n)⁻¹ • (x'₂ n - q) + ((r₂ n)⁻¹ • (x'₂ n - q) - u_inf) =
            (r₂ n)⁻¹ • (z - q) - u_inf by abel, smul_sub, smul_inv_smul₀ (hr₂_pos n).ne']
        abel
      rw [heq]
      calc ‖(w - z) + r₂ n • ((z_res - x_res) + (x_res - u_inf))‖
          ≤ ‖w - z‖ + r₂ n * (‖z_res - x_res‖ + ‖x_res - u_inf‖) := by
            refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
            rw [norm_smul, Real.norm_of_nonneg (hr₂_pos n).le]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hr₂_pos n).le
        _ < r₂ n * δ_g + r₂ n * (s_0 / 2 + δ_g) :=
            add_lt_add hw (mul_lt_mul_of_pos_left (add_lt_add hz_x hn_x'₂) (hr₂_pos n))
        _ ≤ r₂ n * R_U := by
            have hle : δ_g + (s_0 / 2 + δ_g) ≤ R_U := by dsimp only [δ_g]; linarith
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left hle (hr₂_pos n).le
    have hz_in_U : z ∈ ball (q + r₂ n • u_inf) (r₂ n * R_U) :=
      hball_sub_U (mem_ball_self (mul_pos (hr₂_pos n) hδ_g_pos))
    obtain ⟨d_z, hd_z, hden_z⟩ := hV₂_low n l₀ z hz_supp hz_in_U
    have hden_pi : Tendsto (fun t ↦ (surfaceVarifoldMass (V₂ n l₀)).real (ball z t) / (Real.pi * t ^ 2))
        (𝓝[>] 0) (𝓝 (d_z / Real.pi)) := by simpa [div_div, mul_comm] using hden_z.div_const Real.pi
    have hball_sub_2 : ball z (r₂ n * (2 * δ_g)) ⊆ ball (q + r₂ n • u_inf) (r₂ n * R_U) := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have heq : w - (q + r₂ n • u_inf) = (w - z) + r₂ n • ((z_res - x_res) + (x_res - u_inf)) := by
        dsimp only [z_res, x_res]
        rw [show (r₂ n)⁻¹ • (z - q) - (r₂ n)⁻¹ • (x'₂ n - q) + ((r₂ n)⁻¹ • (x'₂ n - q) - u_inf) =
            (r₂ n)⁻¹ • (z - q) - u_inf by abel, smul_sub, smul_inv_smul₀ (hr₂_pos n).ne']
        abel
      rw [heq]
      calc ‖(w - z) + r₂ n • ((z_res - x_res) + (x_res - u_inf))‖
          ≤ ‖w - z‖ + r₂ n * (‖z_res - x_res‖ + ‖x_res - u_inf‖) := by
            refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
            rw [norm_smul, Real.norm_of_nonneg (hr₂_pos n).le]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hr₂_pos n).le
        _ < r₂ n * (2 * δ_g) + r₂ n * (s_0 / 2 + δ_g) :=
            add_lt_add hw (mul_lt_mul_of_pos_left (add_lt_add hz_x hn_x'₂) (hr₂_pos n))
        _ ≤ r₂ n * R_U := by
            have hle : 2 * δ_g + (s_0 / 2 + δ_g) ≤ R_U := by dsimp only [δ_g]; linarith
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left hle (hr₂_pos n).le
    have hcorr := (hV₂_weak n l₀).density_le_corrected_ratio hball_sub_2
      (by have hle : 2 * δ_g ≤ R_U := by dsimp only [δ_g]; linarith
          exact (mul_le_mul_of_nonneg_left hle (hr₂_pos n).le).trans hn_r.le)
      hden_pi ⟨mul_pos (hr₂_pos n) hδ_g_pos,
        mul_lt_mul_of_pos_left (by linarith [hδ_g_pos] : δ_g < 2 * δ_g) (hr₂_pos n)⟩
    have h1_le : (1 : ℝ) ≤ d_z / Real.pi := (one_le_div Real.pi_pos).mpr hd_z
    have hball_eq : (surfaceVarifoldMass (V₂ n l₀)).real (ball z (r₂ n * δ_g)) /
        (Real.pi * (r₂ n * δ_g) ^ 2) =
        (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l₀))).real (ball z_res δ_g) /
          (Real.pi * δ_g ^ 2) := by
      rw [Measure.real, Measure.real,
        surfaceVarifoldMass_parabolicRescale_apply q (hr₂_pos n) isOpen_ball.measurableSet,
        preimage_ball_parabolicRescale q z_res (hr₂_pos n),
        show q + r₂ n • z_res = z by dsimp only [z_res]; rw [smul_inv_smul₀ (hr₂_pos n).ne', add_sub_cancel],
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
      field_simp [(hr₂_pos n).ne', Real.pi_ne_zero]
    rw [hball_eq] at hcorr
    have hnorm_z_le : ‖z‖ ≤ ‖q + r₂ n • u_inf‖ + 1 := by
      have := mem_ball.mp hz_in_U
      rw [dist_eq_norm] at this
      have h1 := norm_add_le (z - (q + r₂ n • u_inf)) (q + r₂ n • u_inf)
      rw [show z - (q + r₂ n • u_inf) + (q + r₂ n • u_inf) = z by abel] at h1
      exact h1.trans ((add_le_add_left (this.le.trans hn_r.le) _).trans_eq (add_comm _ _))
    have hexp_le : Real.exp (((‖z‖ + 1) / 2) * (r₂ n * δ_g)) ≤
        Real.exp (((‖q + r₂ n • u_inf‖ + 1) / 2) * (r₂ n * s_0)) := by
      refine Real.exp_le_exp.mpr ?_
      have hz1 : (‖z‖ + 1) / 2 ≤ ‖q + r₂ n • u_inf‖ + 1 := by linarith [norm_nonneg (q + r₂ n • u_inf)]
      have hδ1 : δ_g ≤ s_0 / 2 := by dsimp only [δ_g]; linarith
      calc ((‖z‖ + 1) / 2) * (r₂ n * δ_g)
          ≤ (‖q + r₂ n • u_inf‖ + 1) * (r₂ n * (s_0 / 2)) :=
            mul_le_mul hz1 (mul_le_mul_of_nonneg_left hδ1 (hr₂_pos n).le)
              (mul_nonneg (hr₂_pos n).le hδ_g_pos.le) (by positivity)
        _ = ((‖q + r₂ n • u_inf‖ + 1) / 2) * (r₂ n * s_0) := by ring
    have hhalf_le : (1 / 2 : ℝ) <
        (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l₀))).real (ball z_res δ_g) /
          (Real.pi * δ_g ^ 2) := by
      have hexp_pos : 0 < Real.exp (((‖q + r₂ n • u_inf‖ + 1) / 2) * (r₂ n * s_0)) := Real.exp_pos _
      refine hn_exp.trans_le ?_
      rw [div_le_iff₀ hexp_pos]
      have h1 := h1_le.trans hcorr
      rw [mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_le
        (div_nonneg ENNReal.toReal_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg δ_g))))
    have hlow_K1 : ENNReal.ofReal ((Real.pi / 2) * δ_g ^ 2) ≤
        surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l₀)) K_1 := by
      have hfin_b : surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r₂ n) (V₂ n l₀)) (ball z_res δ_g) ≠ ⊤ :=
        ((measure_mono hball_sub_K1).trans_lt (hn_K1.trans ENNReal.ofReal_lt_top)).ne
      refine le_trans ?_ (measure_mono hball_sub_K1)
      rw [← ENNReal.ofReal_toReal hfin_b]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [lt_div_iff₀ (by positivity [hδ_g_pos]), Measure.real] at hhalf_le
      exact (show (Real.pi / 2) * δ_g ^ 2 = (1 / 2) * (Real.pi * δ_g ^ 2) by ring).symm ▸ hhalf_le.le
    exact not_lt.mpr hlow_K1 hn_K1
  -- Apply `exists_unit_normal_dist_le_of_height_flat` and finish with `false_of_normal_approx_and_radial_orthogonal`
  let k_n : ℕ := N₀ + φ_l (ψ n)
  have hx'_supp_n : x'₂ n ∈ (surfaceVarifoldMass (V₂ n l₀)).support := by
    simpa only [V₂, V₁, x'₂, x'₁, ← hφ_l_eq (ψ n)] using hx'_supp (φ_l (ψ n))
  have hx'_ball_n : x'₂ n ∈ ball (q + r₂ n • u_inf) (a₀ * r₂ n * δ_in) := by
    have h := hx'_ball (φ_l (ψ n))
    exact ball_subset_ball (by linarith [mul_pos (mul_pos ha₀.1 (hr₂_pos n)) hδ_in.1]) h
  have hx'_sub_ball : ball (x'₂ n) ρ_n ⊆ ball (q + r₂ n • u_inf) (a₀ * r₂ n * δ_in) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have hx_d := mem_ball.mp hx'_ball_n
    rw [dist_eq_norm] at hx_d
    have h1 : ‖x'₂ n - (q + r₂ n • u_inf)‖ ≤ r₂ n * δ_g := by
      have heq : x'₂ n - (q + r₂ n • u_inf) = r₂ n • ((r₂ n)⁻¹ • (x'₂ n - q) - u_inf) := by
        rw [smul_sub, smul_inv_smul₀ (hr₂_pos n).ne']; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (hr₂_pos n).le]
      exact mul_le_mul_of_nonneg_left hn_x'₂.le (hr₂_pos n).le
    have htri := norm_add_le (w - x'₂ n) (x'₂ n - (q + r₂ n • u_inf))
    rw [show w - x'₂ n + (x'₂ n - (q + r₂ n • u_inf)) = w - (q + r₂ n • u_inf) by abel] at htri
    have hbound : s_0 / 2 + δ_g ≤ a₀ * δ_in := by
      change s_0 / 2 + (1 / 8192 : ℝ) * s_0 ≤ R_U; linarith
    calc ‖w - (q + r₂ n • u_inf)‖ < ρ_n + r₂ n * δ_g := by linarith
      _ = r₂ n * (s_0 / 2 + δ_g) := by dsimp only [ρ_n]; ring
      _ ≤ r₂ n * (a₀ * δ_in) := mul_le_mul_of_nonneg_left hbound (hr₂_pos n).le
      _ = a₀ * r₂ n * δ_in := by ring
  let _ : (V₂ n l₀).Regular := (hsum₁ (ψ n)).1 l₀
  have hρ_le_ub : ρ_n ≤ a₀ * r₂ n * δ_in := by
    have : s_0 / 2 ≤ R_U := by linarith
    dsimp only [ρ_n]; nlinarith [hr₂_pos n]
  have hx'_sub_cb : closedBall (x'₂ n) ρ_n ⊆ ball (q + r₂ n • u_inf) (a₀ * r₂ n * δ_in) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖x'₂ n - (q + r₂ n • u_inf)‖ ≤ r₂ n * δ_g := by
      have heq : x'₂ n - (q + r₂ n • u_inf) = r₂ n • ((r₂ n)⁻¹ • (x'₂ n - q) - u_inf) := by
        rw [smul_sub, smul_inv_smul₀ (hr₂_pos n).ne']; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (hr₂_pos n).le]
      exact mul_le_mul_of_nonneg_left hn_x'₂.le (hr₂_pos n).le
    have htri := norm_add_le (w - x'₂ n) (x'₂ n - (q + r₂ n • u_inf))
    rw [show w - x'₂ n + (x'₂ n - (q + r₂ n • u_inf)) = w - (q + r₂ n • u_inf) by abel] at htri
    have hbound : s_0 / 2 + δ_g < a₀ * δ_in := by
      change s_0 / 2 + (1 / 8192 : ℝ) * s_0 < R_U; linarith
    calc ‖w - (q + r₂ n • u_inf)‖ ≤ ρ_n + r₂ n * δ_g := by linarith
      _ = r₂ n * (s_0 / 2 + δ_g) := by dsimp only [ρ_n]; ring
      _ < r₂ n * (a₀ * δ_in) := mul_lt_mul_of_pos_left hbound (hr₂_pos n)
      _ = a₀ * r₂ n * δ_in := by ring
  have happrox := exists_unit_normal_dist_le_of_height_flat
    (L_star := L_star) (L_tan := L₂ n)
    (r := ρ_n) (H := ‖q‖ + 2) (δ_h := 3 * η_H)
    (by
      have hw := hV₂_weak n l₀
      rwa [show r₂ n * R_U = a₀ * r₂ n * δ_in by dsimp only [R_U]; ring] at hw)
    (h0 := by
      refine ⟨hx'_supp_n, hρ_n_pos, by positivity, ⟨by positivity, by linarith [hη_H_bound]⟩,
        (add_le_add_right (show ρ_n ≤ s_0 * r₂ n by dsimp only [ρ_n]; linarith [mul_pos hs_0_pos (hr₂_pos n)]) _).trans hn_x_norm, ?_, fun s hs ↦ ?_⟩
      · obtain ⟨d_x, hd_x, hd_lim⟩ := hV₂_low n l₀ (x'₂ n) hx'_supp_n
          (by simpa only [R_U, show r₂ n * (a₀ * δ_in) = a₀ * r₂ n * δ_in by ring] using hx'_ball_n)
        exact ⟨d_x, by linarith, hd_lim⟩
      · have hup := hV_up (φ_l (ψ n)) l₀ (x'₂ n) (ball_subset_closedBall hx'_ball_n)
          s ⟨hs.1, hs.2.trans hρ_le_ub⟩
        calc (surfaceVarifoldMass (V₂ n l₀)).real (ball (x'₂ n) s)
            ≤ Real.pi * (1 + η_H) * s ^ 2 := by simpa only [V₂, V₁] using hup
          _ = (3 + 3 * η_H) * (Real.pi / 3) * s ^ 2 := by ring)
    hx'_sub_cb
    (fun z hz hzb ↦ by
      have hz_in_full : z ∈ ball (q + r₂ n • u_inf) (a₀ * r₂ n * δ_in) :=
        hx'_sub_cb (ball_subset_closedBall hzb)
      refine ⟨hz, hρ_n_pos, by positivity, ⟨by positivity, by linarith [hη_H_bound]⟩,
        ?_, ?_, fun s hs ↦ ?_⟩
      · have hnorm_z : ‖z‖ ≤ ‖x'₂ n‖ + ‖z - x'₂ n‖ := by
          simpa using norm_add_le (x'₂ n) (z - x'₂ n)
        have hdz : ‖z - x'₂ n‖ < ρ_n := by have := mem_ball.mp hzb; rwa [dist_eq_norm] at this
        have h1 : ‖z‖ + ρ_n ≤ ‖x'₂ n‖ + ρ_n + ρ_n :=
          add_le_add_left (hnorm_z.trans (add_le_add_right hdz.le _)) ρ_n
        have h2 : ‖x'₂ n‖ + ρ_n + ρ_n = ‖x'₂ n‖ + s_0 * r₂ n := by dsimp only [ρ_n]; ring
        exact (h1.trans_eq h2).trans hn_x_norm
      · obtain ⟨d_z, hd_z, hd_lim⟩ := hV₂_low n l₀ z hz
          (by simpa only [R_U, show r₂ n * (a₀ * δ_in) = a₀ * r₂ n * δ_in by ring] using hz_in_full)
        exact ⟨d_z, by linarith, hd_lim⟩
      · have hup := hV_up (φ_l (ψ n)) l₀ z (ball_subset_closedBall hz_in_full)
          s ⟨hs.1, hs.2.trans hρ_le_ub⟩
        calc (surfaceVarifoldMass (V₂ n l₀)).real (ball z s)
            ≤ Real.pi * (1 + η_H) * s ^ 2 := by simpa only [V₂, V₁] using hup
          _ = (3 + 3 * η_H) * (Real.pi / 3) * s ^ 2 := by ring)
    (by linarith [hη_H_bound]) hn_dr hflat_n
    (fun v hv ↦ by
      have h := hcone_seq (φ_l (ψ n)) v hv
      simpa only [V₂, V₁, x'₂, x'₁, ← hφ_l_eq (ψ n)] using h)
  have hu_in_L : u_inf ∈ L_star :=
    Submodule.starProjection_eq_self_iff.mp (hL_star_eq ▸ hP_u)
  exact false_of_normal_approx_and_radial_orthogonal hL_star_dim (hL_tan_dim (φ_l (ψ n)))
    (hu_norm k_n) hu_in_L (hn_dist_u.trans (by norm_num)) (hL_tan_proj (φ_l (ψ n))) happrox


/-! ## Section 3: Unconditional Theorem 1 Puncture-Filling Closure (Zero Hooks) -/

/-- **Completely Unconditional Theorem 1 Puncture-Filling Closure for Branched Self-Shrinkers**
in arbitrary finite ambient dimension `E`, with zero hook parameters. -/
public theorem unconditional_theorem1_punctureFilling.{uM, uE}
    {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {Q : Set E} {ε : ℝ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    ∃ (ι : Type uE) (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E) (r_end : ι → ℝ)
      (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
      (∀ i, 0 < r_end i) ∧
      (∀ i (z : 𝔻*), ‖D.atlas.immersion (φ i z) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
      (∀ i, c i ∈ Q) ∧
      (Q ⊆ range c) ∧
      (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
      let X := PunctureFilling φ
      let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
      let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
      let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
      (∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold) ∧
      T2Space X ∧
      @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX ∧
      @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX ∧
      Continuous θ_map ∧
      range θ_map = (ν (-1)).support ∧
      θ_map ⁻¹' Q = range (PunctureFilling.center φ) ∧
      IsClosed (θ_map ⁻¹' Q) ∧
      IsDiscrete (θ_map ⁻¹' Q) ∧
      (∀ K' : Set E, IsCompact K' → IsCompact (θ_map ⁻¹' K')) ∧
      (∀ z ∈ (ν (-1)).support \ Q,
        (Nat.card (Quotient (D.atlas.fiberSetoid z)) : ℝ) = θ z) ∧
      (∀ t < 0, (ν t).support = range (fun x : X ↦ Real.sqrt (-t) • θ_map x)) ∧
      (∀ i (z : 𝔻*),
        ‖θ_map (PunctureFilling.disc φ i ⟨z.1, z.2.1⟩) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
      (∀ y : D.atlas.manifold, ∃ (j : D.atlas.ι) (a : ↥(D.atlas.V j)),
        D.atlas.ιMap j a = y ∧
        θ_map (PunctureFilling.incl φ y) = D.atlas.G j a.val ∧
        ContDiffOn ℝ ∞ (D.atlas.G j) (D.atlas.V j) ∧
        chartMeanCurvatureVector (D.atlas.G j) frame a.val +
          (1 / 2 : ℝ) • chartNormalPosition (D.atlas.G j) frame 0 a.val = 0) := by

  let _ : W.Regular := h.2.1
  let _ : IsFiniteMeasureOnCompacts W := inferInstance
  have hQ_sub : Q ⊆ (ν (-1)).support := hQ.2.2.1
  have hQ_disc : IsDiscrete Q := hQ.2.2.2.2.1
  have hQ_fin : ∀ K : Set E, IsCompact K → (Q ∩ K).Finite := fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    exact (hQ.2.2.2.2.2.1 (max R 0) hR0).1.subset
      (inter_subset_inter_right Q (hR.trans (closedBall_subset_closedBall (le_max_left _ _))))
  have hscale : ∀ t < 0, (ν t).support = (Real.sqrt (-t) • ·) '' (ν (-1)).support := by
    intro t ht
    have hnu_t := (h.2.2.2.2.2.2.2.2.2.2 t ht).1
    rw [hnu_t]
    have hs_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (by linarith)
    let hhomeo : E ≃ₜ E := Homeomorph.smulOfNeZero (Real.sqrt (-t)) hs_pos.ne'
    have hhomeo_apply : ∀ x : E, hhomeo x = Real.sqrt (-t) • x := fun _ ↦ rfl
    have hmap : dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) =
        (ENNReal.ofReal (Real.sqrt (-t) ^ 2)) • (ν (-1)).map hhomeo := rfl
    rw [hmap]
    ext z
    constructor
    · intro hz
      refine ⟨hhomeo.symm z, ?_, hhomeo.apply_symm_apply z⟩
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨V, hV_sub, hV_open, hwV⟩ := _root_.mem_nhds_iff.mp hU
      have himg_nhds : hhomeo '' V ∈ 𝓝 z :=
        (hhomeo.isOpenMap V hV_open).mem_nhds ⟨hhomeo.symm z, hwV, hhomeo.apply_symm_apply z⟩
      have hpos := (Measure.mem_support_iff_forall z).mp hz (hhomeo '' V) himg_nhds
      simp only [smul_apply, smul_eq_mul,
        Measure.map_apply hhomeo.measurable (hhomeo.isOpenMap V hV_open).measurableSet,
        Set.preimage_image_eq V hhomeo.injective] at hpos
      have hV_pos : ν (-1) V ≠ 0 := by intro h0; simp [h0] at hpos
      exact pos_iff_ne_zero.mpr fun h0 ↦ hV_pos (measure_mono_null hV_sub h0)
    · rintro ⟨w, hw, rfl⟩
      rw [Measure.mem_support_iff_forall]
      intro U hU
      have hpre : hhomeo ⁻¹' U ∈ 𝓝 w := hhomeo.continuous.continuousAt.preimage_mem_nhds hU
      obtain ⟨V, hV_sub, hV_open, hwV⟩ := _root_.mem_nhds_iff.mp hpre
      have hV_pos : ν (-1) V ≠ 0 :=
        ((Measure.mem_support_iff_forall w).mp hw V (hV_open.mem_nhds hwV)).ne'
      have hmap_pos : ((ν (-1)).map hhomeo) (hhomeo '' V) ≠ 0 := by
        rw [Measure.map_apply hhomeo.measurable (hhomeo.isOpenMap V hV_open).measurableSet,
          Set.preimage_image_eq V hhomeo.injective]
        exact hV_pos
      have hsc_pos : ENNReal.ofReal (Real.sqrt (-t) ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs_pos)).ne'
      have hne : (ENNReal.ofReal (Real.sqrt (-t) ^ 2) • (ν (-1)).map hhomeo) (hhomeo '' V) ≠ 0 := by
        simp only [smul_apply, smul_eq_mul]
        exact mul_ne_zero hsc_pos hmap_pos
      have hsub : hhomeo '' V ⊆ U := by rintro _ ⟨v, hv, rfl⟩; exact hV_sub hv
      exact pos_iff_ne_zero.mpr fun h0 ↦ hne (measure_mono_null hsub h0)
  obtain ⟨r_iso, hiso, hdisj_Q⟩ :=
    exists_pairwise_disjoint_double_isolating_radii D hQ_disc Λ (show 0 < (1 : ℝ) by norm_num)
  have hreg_Q : ∀ q ∈ Q, ∃ r_reg ∈ Ioo 0 (r_iso q),
      ∀ y : D.atlas.manifold,
        D.atlas.immersion y ∈ ball q (2 * r_reg) \ {q} →
        letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
        mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0 :=
    fun q hq ↦ unconditional_exists_radialSq_regular_radius_at_concentration_point h hsel hQ D hq
      (hiso q hq).1 (hiso q hq).2.1
  have hnear_Q : ∀ q ∈ Q, ∀ r > 0, ∃ y : D.atlas.manifold,
      D.atlas.immersion y ∈ ball q r \ {q} :=
    exists_immersion_mem_punctured_ball_of_mem_Q D h.2.2.2.2.1 h.2.2.2.1 hQ_sub
      (fun q hq ↦ ⟨(hiso q hq).1, (hiso q hq).2.1⟩)
  exact theorem1_punctureFilling_of_radialSq_regular D hQ_fin hQ_sub hscale
    (fun q hq ↦ ⟨(hiso q hq).1, (hiso q hq).2.1, (hiso q hq).2.2.2.2⟩) hdisj_Q
    hreg_Q hnear_Q

end LeanGeometry.Ilmanen1995
