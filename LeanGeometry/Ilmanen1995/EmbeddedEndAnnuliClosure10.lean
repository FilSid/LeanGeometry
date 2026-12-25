module

public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure9
public import LeanGeometry.Ilmanen1995.LocalComponentSum
public import LeanGeometry.Ilmanen1995.PlaneSumSupport
public import LeanGeometry.Ilmanen1995.UniformStationaryDisks
public import LeanGeometry.Ilmanen1995.LocalMovingPlaneLimits
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure9
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure8
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure7
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure6
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure5
import all LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure6
import all LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure5
import all LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure4
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure4
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure2
import all LeanGeometry.Ilmanen1995.VagueCompactness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Theorem 2 Assembly (Ilmanen 1995, Part 10)

Builds on `EmbeddedEndAnnuliClosure9` to establish:
1. Local stationarity, radial monotonicity, moving-support lower ball-mass bounds,
   and exact density `1` at `x₀` for subsequential macroscopic limit components
   `C : Fin m₀ → Measure (SurfaceVarifoldPoint E)`.
2. Blowup of each macroscopic limit component `C l` at `x₀` to a single unit-weight
   plane `P_l.markedArea` with `P_l ∈ F₀`.
3. Identification of distinct indices `l₁ ≠ l₂` corresponding to distinct
   intersecting planes `P₁ ≠ P₂` in a spatial tangent cone `C_W`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

/-! ## Section 1: Local Stationarity, Monotonicity & Moving-Support Lower Bounds -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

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
    have hev_r1 := (by simpa using hz.mul_const s₂ : Tendsto (fun n ↦ r n * s₂) atTop (𝓝 0)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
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
      have hpos_r1 : 0 < (μ_n n).real (ball w s₁) / (Real.pi * s₁ ^ 2) :=
        hratio_bot_pos.trans hratio1_gt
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
    have hev_r1 := (by simpa using hz.mul_const (s + δ_w) :
        Tendsto (fun n ↦ r n * (s + δ_w)) atTop (𝓝 0)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨n, hup, hw_n, hexp_n, hr1⟩ := (hev_up.and (hev_w.and (hev_exp.and hev_r1))).exists
    have hrn : 0 < r n := hr n
    have hwn_in : q + r n • w_seq n ∈ ball (q + r n • u) (r n * R_U) := by
      have hmem_cb : w_seq n ∈ closedBall w t :=
        mem_closedBall.mpr (by dsimp only [δ_w] at hw_n; linarith)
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

/-- From `w ∈ supp ‖C_lim‖` and vague convergence `parabolicSurfaceVarifoldRescale q (r n) (V n) → C_lim`,
extract a moving sequence `w_seq n → w` with `q + r n • w_seq n ∈ supp ‖V n‖` along a subsequence. -/
private theorem exists_moving_support_subseq_of_vague_tendsto
    {V : ℕ → Measure (SurfaceVarifoldPoint E)} {C_lim : Measure (SurfaceVarifoldPoint E)}
    [∀ n, (V n).Regular] [C_lim.Regular]
    {q : E} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hconv : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) (V n)) atTop C_lim)
    {w : E} (hw : w ∈ (surfaceVarifoldMass C_lim).support) :
    ∃ (χ : ℕ → ℕ) (w_seq : ℕ → E),
      StrictMono χ ∧ Tendsto w_seq atTop (𝓝 w) ∧
      ∀ k, q + r (χ k) • w_seq k ∈ (surfaceVarifoldMass (V (χ k))).support := by
  let _ : ∀ n, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n))) :=
    fun n ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) (V n)
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hev_ball : ∀ k : ℕ, ∀ᶠ n in atTop,
      0 < surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n)) (ball w ((k + 1 : ℝ)⁻¹)) := by
    intro k
    let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass C_lim) :=
      isFiniteMeasureOnCompacts_surfaceVarifoldMass C_lim
    have hpos : 0 < surfaceVarifoldMass C_lim (ball w ((k + 1 : ℝ)⁻¹)) :=
      Metric.nhds_basis_ball.mem_measureSupport.mp hw _ (by positivity)
    exact eventually_measure_open_gt_of_vague_tendsto' hconv.surfaceVarifoldMass isOpen_ball hpos
  have hex_step : ∀ k N : ℕ, ∃ n ≥ N, ∃ y ∈ ball w ((k + 1 : ℝ)⁻¹),
      q + r n • y ∈ (surfaceVarifoldMass (V n)).support := by
    intro k N
    obtain ⟨n, hnN, hn_pos⟩ := ((eventually_ge_atTop N).and (hev_ball k)).exists
    have hmass_V : 0 < surfaceVarifoldMass (V n) (ball (q + r n • w) (r n * (k + 1 : ℝ)⁻¹)) := by
      rw [surfaceVarifoldMass_parabolicRescale_apply q (hr n) isOpen_ball.measurableSet,
        preimage_ball_parabolicRescale q w (hr n)] at hn_pos
      exact pos_of_mul_pos_right hn_pos (by positivity)
    have hnonempty : (ball (q + r n • w) (r n * (k + 1 : ℝ)⁻¹) ∩ (surfaceVarifoldMass (V n)).support).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hzero : surfaceVarifoldMass (V n) (ball (q + r n • w) (r n * (k + 1 : ℝ)⁻¹)) = 0 := by
        have hsub : ball (q + r n • w) (r n * (k + 1 : ℝ)⁻¹) ⊆ ((surfaceVarifoldMass (V n)).support)ᶜ :=
          fun z hz hzs ↦ by
            have : z ∈ (∅ : Set E) := hempty ▸ ⟨hz, hzs⟩
            exact this
        exact measure_mono_null hsub Measure.measure_compl_support
      exact hmass_V.ne' hzero
    obtain ⟨z, hzb, hzs⟩ := hnonempty
    let y : E := (r n)⁻¹ • (z - q)
    have hy_eq : q + r n • y = z := by
      dsimp only [y]; rw [smul_inv_smul₀ (hr n).ne']; abel
    have hy_ball : y ∈ ball w ((k + 1 : ℝ)⁻¹) := by
      rw [mem_ball, dist_eq_norm] at hzb ⊢
      have heq : y - w = (r n)⁻¹ • (z - (q + r n • w)) := by
        dsimp only [y]; rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ (hr n).ne']; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le)]
      calc (r n)⁻¹ * ‖z - (q + r n • w)‖ < (r n)⁻¹ * (r n * (k + 1 : ℝ)⁻¹) :=
            mul_lt_mul_of_pos_left hzb (inv_pos.mpr (hr n))
        _ = (k + 1 : ℝ)⁻¹ := by field_simp [(hr n).ne']
    exact ⟨n, hnN, y, hy_ball, hy_eq.symm ▸ hzs⟩
  let build : ℕ → Σ n : ℕ, {y : E // q + r n • y ∈ (surfaceVarifoldMass (V n)).support} :=
    Nat.rec
      (let h := hex_step 0 0; ⟨h.choose, h.choose_spec.2.choose, h.choose_spec.2.choose_spec.2⟩)
      (fun k prev ↦
        let h := hex_step (k + 1) (prev.1 + 1)
        ⟨h.choose, h.choose_spec.2.choose, h.choose_spec.2.choose_spec.2⟩)
  let χ : ℕ → ℕ := fun k ↦ (build k).1
  let w_seq : ℕ → E := fun k ↦ (build k).2.1
  have hχ_step : ∀ k, χ k < χ (k + 1) := fun k ↦ by
    change (build k).1 < (hex_step (k + 1) ((build k).1 + 1)).choose
    have hge := (hex_step (k + 1) ((build k).1 + 1)).choose_spec.1
    omega
  have hχ : StrictMono χ := strictMono_nat_of_lt_succ hχ_step
  have hball_k : ∀ k, dist (w_seq k) w < (k + 1 : ℝ)⁻¹ := by
    intro k
    cases k with
    | zero =>
      exact mem_ball.mp (hex_step 0 0).choose_spec.2.choose_spec.1
    | succ k =>
      exact mem_ball.mp (hex_step (k + 1) ((build k).1 + 1)).choose_spec.2.choose_spec.1
  have hw_tend : Tendsto w_seq atTop (𝓝 w) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hball_k k).trans ?_⟩
    have h1 : (k + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact lt_of_le_of_lt h1 (by simpa [one_div] using hN)
  exact ⟨χ, w_seq, hχ, hw_tend, fun k ↦ (build k).2.2⟩

end Helpers

/-! ## Section 2: Macroscopic Limit Component Stationarity, Monotonicity & Unit Density -/

section MacroLimitComponents

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Macroscopic limit component package with stationarity, monotonicity, lower ball-mass
bounds, and exact unit density at `x₀`**:
upgrades `EmbeddedEndAnnuliClosure9.macro_unit_components_weak_with_unit_density_along_seq`
by passing to a subsequential vague limit `C : Fin m₀ → Measure (SurfaceVarifoldPoint E)`. -/
public theorem macro_limit_components_stationary_unit_density
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W C_W : Measure (SurfaceVarifoldPoint E)} [W.Regular] [C_W.Regular]
    {Λ : Measure E} [Λ.Regular]
    {q x₀ : E} {r₁ a₀ η_H : ℝ} {r : ℕ → ℝ} {m₀ : ℕ}
    (hr₁ : 0 < r₁) (hΛ_fin : Λ (ball q r₁) ≠ ⊤)
    (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    (hx₀ : ‖x₀‖ = 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) (1 / 16))
    (hm₀ : 0 < m₀) (hη_pos : 0 < η_H) (hη_le : η_H ≤ 1)
    (hη_small : (m₀ : ℝ) * η_H < 1)
    (hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hDef : ∀ R, 0 < R → Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0))
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    (hMass : ∀ s ∈ Ioo (0 : ℝ) (4 * a₀),
      surfaceVarifoldMass C_W (ball x₀ s) = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2))
    (hW_int : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ ball q (2 * r₁) \ {q} →
      ∃ n : ℕ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 (n : ℝ))) :
    ∃ (δ_in : ℝ) (_ : δ_in ∈ Ioo (0 : ℝ) (1 / 2))
      (φ : ℕ → ℕ) (V : ℕ → Fin m₀ → Measure (SurfaceVarifoldPoint E))
      (C : Fin m₀ → Measure (SurfaceVarifoldPoint E)),
      let R_U := a₀ * δ_in
      StrictMono φ ∧
      (∀ l, (C l).Regular) ∧
      (∀ n, IsLocalComponentSum W (V n) (ball (q + r (φ n) • x₀) (r (φ n) * R_U))) ∧
      (∀ n l, IsWeakStaticSurfaceShrinkerOn (V n l) (ball (q + r (φ n) • x₀) (r (φ n) * R_U))) ∧
      (∀ l, VagueMeasureTendsto
        (fun n ↦ parabolicSurfaceVarifoldRescale q (r (φ n)) (V n l)) atTop (C l)) ∧
      C_W.restrict (Prod.fst ⁻¹' ball x₀ R_U) =
        ∑ l, (C l).restrict (Prod.fst ⁻¹' ball x₀ R_U) ∧
      (∀ l, ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y → tsupport Y ⊆ ball x₀ R_U →
        surfaceVarifoldFirstVariation (C l) Y = 0) ∧
      (∀ l, ∀ w ∈ ball x₀ R_U, ∀ R : ℝ, ball w R ⊆ ball x₀ R_U →
        ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ ≤ R →
          (surfaceVarifoldMass (C l)).real (ball w s₁) / (Real.pi * s₁ ^ 2) ≤
            (surfaceVarifoldMass (C l)).real (ball w s₂) / (Real.pi * s₂ ^ 2)) ∧
      (∀ l, ∀ z ∈ closedBall x₀ R_U, ∀ s ∈ Ioo (0 : ℝ) R_U,
        surfaceVarifoldMass (C l) (ball z s) ≤ ENNReal.ofReal (Real.pi * (1 + η_H) * s ^ 2)) ∧
      (∀ l, ∀ w ∈ (surfaceVarifoldMass (C l)).support, w ∈ ball x₀ R_U →
        ∀ s : ℝ, 0 < s → ball w s ⊆ ball x₀ R_U →
          ENNReal.ofReal (Real.pi * s ^ 2) ≤ surfaceVarifoldMass (C l) (ball w s)) ∧
      (∀ l, x₀ ∈ (surfaceVarifoldMass (C l)).support ∧
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (C l)).real (ball x₀ s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 1)) := by
  obtain ⟨δ_in, hδ_in, hev⟩ := macro_unit_components_weak_with_unit_density_along_seq
    hr₁ hΛ_fin hr hzero hx₀ ha₀ hm₀ hη_pos hη_le hη_small hSmooth hV hDef hΛ ht hMass hW_int
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  let r' : ℕ → ℝ := fun n ↦ r (n + N)
  have hr' : ∀ n, 0 < r' n := fun n ↦ hr (n + N)
  have ht' : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r' n) W) atTop C_W :=
    ht.comp (tendsto_add_atTop_nat N)
  choose V₀ hV₀_sum hV₀_weak hV₀_ub hV₀_den1 _ using fun n ↦ hN (n + N) (Nat.le_add_left N n)
  obtain ⟨C, ψ, hψ, hCr, hConv, hCub⟩ :=
    rescaled_macro_components_subseq_limit hr' ha₀.1 hδ_in.1 hη_pos ht' hV₀_sum hV₀_ub
  let φ : ℕ → ℕ := fun n ↦ ψ n + N
  have hφ : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) N
  let R_U : ℝ := a₀ * δ_in
  have hR_U_pos : 0 < R_U := mul_pos ha₀.1 hδ_in.1
  let V : ℕ → Fin m₀ → Measure (SurfaceVarifoldPoint E) := fun n ↦ V₀ (ψ n)
  let _ : ∀ l, (C l).Regular := hCr
  have hrad_eq : ∀ n, a₀ * r' (ψ n) * δ_in = r (φ n) * R_U := fun n ↦ by
    dsimp only [r', φ, R_U]; ring
  have hsum_V : ∀ n, IsLocalComponentSum W (V n) (ball (q + r (φ n) • x₀) (r (φ n) * R_U)) :=
    fun n ↦ by
      rw [← hrad_eq n]
      exact hV₀_sum (ψ n)
  have hweak_V : ∀ n l, IsWeakStaticSurfaceShrinkerOn (V n l) (ball (q + r (φ n) • x₀) (r (φ n) * R_U)) :=
    fun n l ↦ by
      rw [← hrad_eq n]
      exact hV₀_weak (ψ n) l
  have hrφ_pos : ∀ n, 0 < r (φ n) := fun n ↦ hr (φ n)
  have hrφ_zero : Tendsto (fun n ↦ r (φ n)) atTop (𝓝 0) := hzero.comp hφ.tendsto_atTop
  have hsum_eq : C_W.restrict (Prod.fst ⁻¹' ball x₀ R_U) =
      ∑ l, (C l).restrict (Prod.fst ⁻¹' ball x₀ R_U) :=
    rescaled_component_sum_eq_restrict hrφ_pos (ht.comp hφ.tendsto_atTop) hConv hsum_V
  have hη_small' : ((m₀ : ℝ) - 1) * η_H < 1 := by linarith
  have hClow_pigeon := macro_components_sum_ball_mass_bounds hη_pos hη_small' hsum_eq
    (fun s hs ↦ hMass s ⟨hs.1, by nlinarith [hs.2, hδ_in.2, ha₀.1]⟩)
    (fun l s hs ↦ hCub l x₀ (mem_closedBall_self hR_U_pos.le) s hs)
  have hC_stat : ∀ l, ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      tsupport Y ⊆ ball x₀ R_U → surfaceVarifoldFirstVariation (C l) Y = 0 := by
    intro l Y hY hYc hYS
    let _ : ∀ n, (V n l).Regular := fun n ↦ (hsum_V n).1 l
    exact firstVariation_eq_zero_of_rescaled_weak_limits hrφ_pos hrφ_zero (fun n ↦ hweak_V n l)
      (hConv l) hY hYc hYS
  have hC_mono : ∀ l, ∀ w ∈ ball x₀ R_U, ∀ R : ℝ, ball w R ⊆ ball x₀ R_U →
      ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ ≤ R →
        (surfaceVarifoldMass (C l)).real (ball w s₁) / (Real.pi * s₁ ^ 2) ≤
          (surfaceVarifoldMass (C l)).real (ball w s₂) / (Real.pi * s₂ ^ 2) := by
    intro l w _hw R hSub s₁ s₂ hs₁ hs₁₂ hs₂
    let _ : ∀ n, (V n l).Regular := fun n ↦ (hsum_V n).1 l
    exact limit_ball_ratio_mono_on hrφ_pos hrφ_zero (fun n ↦ hweak_V n l) (hConv l)
      hSub hs₁ hs₁₂ hs₂
  have hC_low_supp : ∀ l, ∀ w ∈ (surfaceVarifoldMass (C l)).support, w ∈ ball x₀ R_U →
      ∀ s : ℝ, 0 < s → ball w s ⊆ ball x₀ R_U →
        ENNReal.ofReal (Real.pi * s ^ 2) ≤ surfaceVarifoldMass (C l) (ball w s) := by
    intro l w hw hw_in s hs hSub
    let _ : ∀ n, (V n l).Regular := fun n ↦ (hsum_V n).1 l
    obtain ⟨χ, w_seq, hχ, hw_tend, hw_supp⟩ :=
      exists_moving_support_subseq_of_vague_tendsto hrφ_pos (hConv l) hw
    let _ : ∀ k, (V (χ k) l).Regular := fun k ↦ (hsum_V (χ k)).1 l
    have hlow_k : ∀ k, ∀ z ∈ (surfaceVarifoldMass (V (χ k) l)).support,
        z ∈ ball (q + r (φ (χ k)) • x₀) (r (φ (χ k)) * R_U) →
          ∃ d : ℝ, Real.pi ≤ d ∧
            Tendsto (fun t ↦ (surfaceVarifoldMass (V (χ k) l)).real (ball z t) / t ^ 2)
              (𝓝[>] 0) (𝓝 d) := by
      intro k z hzs hzb
      have hden := hV₀_den1 (ψ (χ k)) l z hzs (by rwa [hrad_eq (χ k)])
      refine ⟨Real.pi, le_rfl, ?_⟩
      have := hden.const_mul Real.pi
      rw [mul_one] at this
      refine this.congr fun t ↦ ?_
      change Real.pi * ((surfaceVarifoldMass (V (χ k) l)).real (ball z t) / (Real.pi * t ^ 2)) =
        (surfaceVarifoldMass (V (χ k) l)).real (ball z t) / t ^ 2
      field_simp [Real.pi_ne_zero]
    exact (limit_lower_ball_mass_of_moving_support
      (fun k ↦ hrφ_pos (χ k)) (hrφ_zero.comp hχ.tendsto_atTop)
      (fun k ↦ hweak_V (χ k) l) hlow_k
      ((hConv l).comp hχ.tendsto_atTop) hw_tend hw_supp hw_in).2 s hs hSub
  have hC_x₀_den : ∀ l, x₀ ∈ (surfaceVarifoldMass (C l)).support ∧
      Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (C l)).real (ball x₀ s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
    have hx₀_supp : ∀ l, x₀ ∈ (surfaceVarifoldMass (C l)).support := by
      intro l
      rw [Metric.nhds_basis_ball.mem_measureSupport]
      intro s hs
      let s' := min s (R_U / 2)
      have hs'_pos : 0 < s' := lt_min hs (half_pos hR_U_pos)
      have hs'_mem : s' ∈ Ioo (0 : ℝ) R_U := ⟨hs'_pos, (min_le_right _ _).trans_lt (half_lt_self hR_U_pos)⟩
      have hlow := hClow_pigeon l s' hs'_mem
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by
        have : 0 < 1 - ((m₀ : ℝ) - 1) * η_H := by linarith
        positivity)) (hlow.trans (measure_mono (ball_subset_ball (min_le_left _ _))))
    have hθ_ex : ∀ l, ∃ θ : ℝ, 1 ≤ θ ∧
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (C l)).real (ball x₀ s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 θ) := by
      intro l
      let g : ℝ → ℝ := fun s ↦ (surfaceVarifoldMass (C l)).real (ball x₀ s) / (Real.pi * s ^ 2)
      let S_g : Set ℝ := g '' Ioo (0 : ℝ) R_U
      have hne : S_g.Nonempty := ⟨g (R_U / 2), R_U / 2, ⟨half_pos hR_U_pos, half_lt_self hR_U_pos⟩, rfl⟩
      have hbdd : BddBelow S_g := by
        refine ⟨1, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        have hlow := hC_low_supp l x₀ (hx₀_supp l) (mem_ball_self hR_U_pos) s hs.1 (ball_subset_ball hs.2.le)
        have hfin : surfaceVarifoldMass (C l) (ball x₀ s) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCub l x₀ (mem_closedBall_self hR_U_pos.le) s hs)
        have hreal : Real.pi * s ^ 2 ≤ (surfaceVarifoldMass (C l)).real (ball x₀ s) := by
          rw [Measure.real]
          exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hlow
        exact (one_le_div (by positivity [hs.1])).mpr hreal
      refine ⟨sInf S_g, le_csInf hne (by
        rintro _ ⟨s, hs, rfl⟩
        have hlow := hC_low_supp l x₀ (hx₀_supp l) (mem_ball_self hR_U_pos) s hs.1 (ball_subset_ball hs.2.le)
        have hfin : surfaceVarifoldMass (C l) (ball x₀ s) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCub l x₀ (mem_closedBall_self hR_U_pos.le) s hs)
        have hreal : Real.pi * s ^ 2 ≤ (surfaceVarifoldMass (C l)).real (ball x₀ s) := by
          rw [Measure.real]
          exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hlow
        exact (one_le_div (by positivity [hs.1])).mpr hreal), ?_⟩
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hs₀_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S_g) hε)
      refine ⟨s₀, hs₀.1, fun s hs_pos hs_dist ↦ ?_⟩
      have hs_lt : s < s₀ := by
        have := abs_lt.mp (by simpa [Real.dist_eq] using hs_dist)
        linarith
      have hge : sInf S_g ≤ g s := csInf_le hbdd ⟨s, ⟨hs_pos, hs_lt.trans hs₀.2⟩, rfl⟩
      have hle : g s ≤ g s₀ := hC_mono l x₀ (mem_ball_self hR_U_pos) R_U (Subset.refl _) s s₀ hs_pos hs_lt hs₀.2.le
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    choose θ hθ_ge hθ_lim using hθ_ex
    have hsum_θ : ∑ l : Fin m₀, θ l = (m₀ : ℝ) := by
      have hlim_sum : Tendsto (fun s : ℝ ↦
          ∑ l : Fin m₀, (surfaceVarifoldMass (C l)).real (ball x₀ s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 (∑ l : Fin m₀, θ l)) :=
        tendsto_finsetSum Finset.univ fun l _ ↦ hθ_lim l
      have hconst : Tendsto (fun _ : ℝ ↦ (m₀ : ℝ)) (𝓝[>] 0) (𝓝 (m₀ : ℝ)) := tendsto_const_nhds
      have hcongr : (fun s : ℝ ↦
          ∑ l : Fin m₀, (surfaceVarifoldMass (C l)).real (ball x₀ s) / (Real.pi * s ^ 2)) =ᶠ[𝓝[>] 0]
          (fun _ : ℝ ↦ (m₀ : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsGT hR_U_pos] with s hs
        rw [← Finset.sum_div]
        have hsum_m : ∑ l : Fin m₀, (surfaceVarifoldMass (C l)).real (ball x₀ s) =
            (m₀ : ℝ) * Real.pi * s ^ 2 := by
          have hsub : Prod.fst ⁻¹' ball x₀ s ⊆ (Prod.fst ⁻¹' ball x₀ R_U : Set (SurfaceVarifoldPoint E)) :=
            preimage_mono (ball_subset_ball hs.2.le)
          have hBm : MeasurableSet (Prod.fst ⁻¹' ball x₀ s : Set (SurfaceVarifoldPoint E)) :=
            isOpen_ball.measurableSet.preimage measurable_fst
          have heq_m : ∑ l : Fin m₀, surfaceVarifoldMass (C l) (ball x₀ s) =
              ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2) := by
            rw [← hMass s ⟨hs.1, by nlinarith [hs.2, hδ_in.2, ha₀.1]⟩]
            have hres_eq : ∀ (μ : Measure (SurfaceVarifoldPoint E)),
                μ (Prod.fst ⁻¹' ball x₀ s) =
                  μ.restrict (Prod.fst ⁻¹' ball x₀ R_U) (Prod.fst ⁻¹' ball x₀ s) := fun μ ↦ by
              rw [Measure.restrict_apply hBm, inter_eq_left.mpr hsub]
            rw [surfaceVarifoldMass, Measure.map_apply measurable_fst isOpen_ball.measurableSet,
              hres_eq C_W, hsum_eq, sum_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hres_eq (C j), surfaceVarifoldMass,
              Measure.map_apply measurable_fst isOpen_ball.measurableSet]
          have hfin_l : ∀ l : Fin m₀, surfaceVarifoldMass (C l) (ball x₀ s) ≠ ⊤ := fun l ↦
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCub l x₀ (mem_closedBall_self hR_U_pos.le) s hs)
          have := congrArg ENNReal.toReal heq_m
          rw [ENNReal.toReal_sum (fun l _ ↦ hfin_l l), ENNReal.toReal_ofReal (by positivity)] at this
          simpa [Measure.real] using this
        rw [hsum_m]
        field_simp [Real.pi_ne_zero, hs.1.ne']
      exact tendsto_nhds_unique hlim_sum (hconst.congr' hcongr.symm)
    have hθ_eq_one : ∀ l : Fin m₀, θ l = 1 := by
      intro l
      have hcard : ∑ _j : Fin m₀, (1 : ℝ) = (m₀ : ℝ) := by simp
      have hdiff_nn : ∑ j : Fin m₀, (θ j - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_θ, hcard, sub_self]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hθ_ge j)).mp hdiff_nn
      linarith [hzero l (Finset.mem_univ l)]
    intro l
    exact ⟨hx₀_supp l, hθ_eq_one l ▸ hθ_lim l⟩
  exact ⟨δ_in, hδ_in, φ, V, C, hφ, hCr, hsum_V, hweak_V, hConv, hsum_eq,
    hC_stat, hC_mono, hCub, hC_low_supp, hC_x₀_den⟩

end MacroLimitComponents

/-! ## Section 3: Plane Blowup of Macroscopic Limit Components & Distinct Index Extraction -/

section MacroLimitPlaneBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Single-plane blowup of a stationary unit-density macroscopic limit component**:
given a regular measure `C_l` that is stationary on `ball x₀ R_U`, satisfies radial
monotonicity, uniform upper ball mass `≤ π * (1 + η_H) * s²`, lower ball mass
`≥ π * s²` at every support point in `ball x₀ R_U`, and exact density `1` at `x₀`,
every sequence `s n → 0⁺` has a subsequence along which
`parabolicSurfaceVarifoldRescale x₀ (s (χ k)) C_l → P_l.markedArea` vaguely for some
`P_l : SurfacePlane E`. If additionally `C_l.restrict (ball x₀ R_U) ≤ C_W.restrict (ball x₀ R_U)`
for a finite plane sum `C_W = ∑ P ∈ F, (n_Q P : ℝ≥0∞) • P.markedArea`, then
`P_l ∈ F.filter (fun P ↦ P.val x₀ = x₀)`. -/
public theorem exists_plane_blowup_of_macro_limit_component
    {C_l : Measure (SurfaceVarifoldPoint E)} [C_l.Regular]
    {x₀ : E} {R_U η_H : ℝ} {s : ℕ → ℝ}
    (hR_U : 0 < R_U) (hη_pos : 0 < η_H)
    (hs_pos : ∀ n, 0 < s n) (hs_zero : Tendsto s atTop (𝓝 0))
    (hstat : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      tsupport Y ⊆ ball x₀ R_U → surfaceVarifoldFirstVariation C_l Y = 0)
    (hmono : ∀ w ∈ ball x₀ R_U, ∀ R : ℝ, ball w R ⊆ ball x₀ R_U →
      ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ ≤ R →
        (surfaceVarifoldMass C_l).real (ball w s₁) / (Real.pi * s₁ ^ 2) ≤
          (surfaceVarifoldMass C_l).real (ball w s₂) / (Real.pi * s₂ ^ 2))
    (hub : ∀ z ∈ closedBall x₀ R_U, ∀ t ∈ Ioo (0 : ℝ) R_U,
      surfaceVarifoldMass C_l (ball z t) ≤ ENNReal.ofReal (Real.pi * (1 + η_H) * t ^ 2))
    (hlow_supp : ∀ w ∈ (surfaceVarifoldMass C_l).support, w ∈ ball x₀ R_U →
      ∀ t : ℝ, 0 < t → ball w t ⊆ ball x₀ R_U →
        ENNReal.ofReal (Real.pi * t ^ 2) ≤ surfaceVarifoldMass C_l (ball w t))
    (hx₀_supp : x₀ ∈ (surfaceVarifoldMass C_l).support)
    (hx₀_den1 : Tendsto (fun t : ℝ ↦ (surfaceVarifoldMass C_l).real (ball x₀ t) / (Real.pi * t ^ 2))
      (𝓝[>] 0) (𝓝 1)) :
    ∃ (χ : ℕ → ℕ) (P_l : SurfacePlane E),
      StrictMono χ ∧
      VagueMeasureTendsto
        (fun k ↦ parabolicSurfaceVarifoldRescale x₀ (s (χ k)) C_l) atTop P_l.markedArea := by
  let D_seq : ℕ → Measure (SurfaceVarifoldPoint E) :=
    fun n ↦ parabolicSurfaceVarifoldRescale x₀ (s n) C_l
  let _ : ∀ n, IsFiniteMeasureOnCompacts (D_seq n) :=
    fun n ↦ isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale x₀ (hs_pos n) C_l
  have hmass_cb : ∀ K : Set (SurfaceVarifoldPoint E), IsCompact K →
      ∃ M : ℝ≥0, ∀ n, D_seq n K ≤ M := by
    intro K hK
    obtain ⟨R₀, hR₀_pos, hR₀⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ Prod.fst '' K ⊆ ball (0 : E) R₀ := by
      have hKb : Bornology.IsBounded (Prod.fst '' K) := (hK.image continuous_fst).isBounded
      obtain ⟨R, hR⟩ := hKb.subset_ball 0
      exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
    obtain ⟨N, hN⟩ := ((by simpa using hs_zero.mul_const R₀ :
        Tendsto (fun n ↦ s n * R₀) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U)).exists_forall_of_atTop
    have htail : ∀ n ≥ N, D_seq n K ≤ ENNReal.ofReal (Real.pi * (1 + η_H) * R₀ ^ 2) := fun n hn ↦ by
      calc D_seq n K ≤ D_seq n (Prod.fst ⁻¹' ball (0 : E) R₀) :=
            measure_mono (fun p hp ↦ hR₀ ⟨p, hp, rfl⟩)
        _ = surfaceVarifoldMass (D_seq n) (ball (0 : E) R₀) := by
            rw [surfaceVarifoldMass, Measure.map_apply measurable_fst isOpen_ball.measurableSet]
        _ = ENNReal.ofReal ((s n)⁻¹ ^ 2) * surfaceVarifoldMass C_l (ball x₀ (s n * R₀)) := by
            rw [surfaceVarifoldMass_parabolicRescale_apply x₀ (hs_pos n) isOpen_ball.measurableSet,
              preimage_ball_parabolicRescale x₀ 0 (hs_pos n), smul_zero, add_zero]
        _ ≤ ENNReal.ofReal ((s n)⁻¹ ^ 2) *
              ENNReal.ofReal (Real.pi * (1 + η_H) * (s n * R₀) ^ 2) :=
            mul_le_mul_right (hub x₀ (mem_closedBall_self hR_U.le) (s n * R₀)
              ⟨mul_pos (hs_pos n) hR₀_pos, hN n hn⟩) _
        _ = ENNReal.ofReal (Real.pi * (1 + η_H) * R₀ ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 1; field_simp [(hs_pos n).ne']
    let M_tail : ℝ≥0 := ⟨Real.pi * (1 + η_H) * R₀ ^ 2, by positivity⟩
    let M_head : ℝ≥0 := (Finset.range N).sup fun n ↦ (D_seq n K).toNNReal
    refine ⟨max M_tail M_head, fun n ↦ ?_⟩
    by_cases hn : n ≥ N
    · exact (htail n hn).trans (by
        have : ENNReal.ofReal (Real.pi * (1 + η_H) * R₀ ^ 2) = (M_tail : ℝ≥0∞) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
        rw [this]; exact_mod_cast le_max_left M_tail M_head)
    · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
      have hfin : D_seq n K ≠ ⊤ := hK.measure_lt_top.ne
      calc D_seq n K = ((D_seq n K).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
        _ ≤ (M_head : ℝ≥0∞) := by exact_mod_cast Finset.le_sup (f := fun k ↦ (D_seq k K).toNNReal) hmem
        _ ≤ ((max M_tail M_head : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_max_right M_tail M_head
  obtain ⟨D_inf, χ, hχ, hD_reg, hD_conv⟩ :=
    exists_vague_subseq_of_uniform_compact_mass D_seq hmass_cb
  let _ : D_inf.Regular := hD_reg
  let s_χ : ℕ → ℝ := fun k ↦ s (χ k)
  have hs_χ_pos : ∀ k, 0 < s_χ k := fun k ↦ hs_pos (χ k)
  have hs_χ_zero : Tendsto s_χ atTop (𝓝 0) := hs_zero.comp hχ.tendsto_atTop
  have hD_stat : IsStationarySurfaceVarifold D_inf := by
    intro Y hY hYc
    obtain ⟨R_Y, hR_Y_pos, hR_Y⟩ : ∃ R_Y : ℝ, 0 < R_Y ∧ tsupport Y ⊆ ball (0 : E) R_Y := by
      obtain ⟨R, hR⟩ := hYc.isBounded.subset_ball 0
      exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
    have hfv_lim : Tendsto
        (fun k ↦ surfaceVarifoldFirstVariation (D_seq (χ k)) Y)
        atTop (𝓝 (surfaceVarifoldFirstVariation D_inf Y)) := hD_conv.firstVariation hY hYc
    have hev_zero : ∀ᶠ k in atTop, surfaceVarifoldFirstVariation (D_seq (χ k)) Y = 0 := by
      filter_upwards [(by simpa using hs_χ_zero.mul_const R_Y :
          Tendsto (fun k ↦ s_χ k * R_Y) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U)] with k hk
      let Y_k : E → E := fun z ↦ Y ((s_χ k)⁻¹ • (z - x₀))
      have hYk_cd : ContDiff ℝ 1 Y_k :=
        hY.comp (((contDiff_id.sub contDiff_const).const_smul (s_χ k)⁻¹))
      have hYk_cs : HasCompactSupport Y_k := by
        let e : E ≃ₜ E := (Homeomorph.subRight x₀).trans (Homeomorph.smulOfNeZero (s_χ k)⁻¹ (inv_ne_zero (hs_χ_pos k).ne'))
        exact hYc.comp_homeomorph e
      have hYk_sub : tsupport Y_k ⊆ ball x₀ R_U := by
        let e : E ≃ₜ E := (Homeomorph.subRight x₀).trans (Homeomorph.smulOfNeZero (s_χ k)⁻¹ (inv_ne_zero (hs_χ_pos k).ne'))
        have hpre : tsupport Y_k = e ⁻¹' tsupport Y := tsupport_comp_eq_preimage Y e
        intro z hz
        rw [hpre, mem_preimage] at hz
        have hmem := mem_ball.mp (hR_Y hz)
        change dist ((s_χ k)⁻¹ • (z - x₀)) 0 < R_Y at hmem
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_χ_pos k).le)] at hmem
        rw [mem_ball, dist_eq_norm]
        have h1 : ‖z - x₀‖ < s_χ k * R_Y := by
          have := mul_lt_mul_of_pos_left hmem (hs_χ_pos k)
          rwa [← mul_assoc, mul_inv_cancel₀ (hs_χ_pos k).ne', one_mul] at this
        exact h1.trans hk
      rw [surfaceVarifoldFirstVariation_parabolicSurfaceVarifoldRescale x₀ (s_χ k) C_l hY]
      exact (mul_eq_zero.mpr (Or.inr (hstat Y_k hYk_cd hYk_cs hYk_sub)))
    exact tendsto_nhds_unique hfv_lim (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass D_inf) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass D_inf
  let _ : ∀ k, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D_seq (χ k))) :=
    fun k ↦ isFiniteMeasureOnCompacts_surfaceVarifoldMass (D_seq (χ k))
  let _ : ∀ k, IsFiniteMeasureOnCompacts (surfaceVarifoldMass ((D_seq ∘ χ) k)) :=
    fun k ↦ isFiniteMeasureOnCompacts_surfaceVarifoldMass (D_seq (χ k))
  have hD_low : ∀ y ∈ (surfaceVarifoldMass D_inf).support, ∀ ρ : ℝ, 0 < ρ →
      ENNReal.ofReal (Real.pi * ρ ^ 2) ≤ surfaceVarifoldMass D_inf (ball y ρ) := by
    intro y hy ρ hρ
    have hlt_cb : ∀ r_a r_b b : ℝ, 0 < r_a → r_a < r_b → 0 < b → b < Real.pi * r_a ^ 2 →
        ENNReal.ofReal b ≤ surfaceVarifoldMass D_inf (closedBall y r_b) := by
      intro r_a r_b b hra hrab _hb_pos hb_lt
      by_contra hbad
      push Not at hbad
      have hev_up := eventually_measure_compact_lt_of_vague_tendsto hD_conv.surfaceVarifoldMass
        (isCompact_closedBall y r_b) hbad
      let δ_y : ℝ := (r_b - r_a) / 2
      have hδ_y_pos : 0 < δ_y := by dsimp only [δ_y]; linarith
      have hball_pos : 0 < surfaceVarifoldMass D_inf (ball y δ_y) :=
        Metric.nhds_basis_ball.mem_measureSupport.mp hy δ_y hδ_y_pos
      have hev_y := eventually_measure_open_gt_of_vague_tendsto' hD_conv.surfaceVarifoldMass
        isOpen_ball hball_pos
      have hev_R := (by simpa using hs_χ_zero.mul_const (‖y‖ + r_b + 1) :
          Tendsto (fun k ↦ s_χ k * (‖y‖ + r_b + 1)) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U)
      obtain ⟨k, hk_up, hk_y, hk_R⟩ := (hev_up.and (hev_y.and hev_R)).exists
      have hsk : 0 < s_χ k := hs_χ_pos k
      have hmass_y_pos : 0 < surfaceVarifoldMass C_l (ball (x₀ + s_χ k • y) (s_χ k * δ_y)) := by
        dsimp only [Function.comp_apply, D_seq] at hk_y
        rw [surfaceVarifoldMass_parabolicRescale_apply x₀ hsk isOpen_ball.measurableSet,
          preimage_ball_parabolicRescale x₀ y hsk] at hk_y
        exact pos_of_mul_pos_right hk_y (by positivity)
      have hne : (ball (x₀ + s_χ k • y) (s_χ k * δ_y) ∩ (surfaceVarifoldMass C_l).support).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hzero : surfaceVarifoldMass C_l (ball (x₀ + s_χ k • y) (s_χ k * δ_y)) = 0 :=
          measure_mono_null (t := ((surfaceVarifoldMass C_l).support)ᶜ)
            (fun z hz hzs ↦ by have : z ∈ (∅ : Set E) := hempty ▸ ⟨hz, hzs⟩; exact this)
            Measure.measure_compl_support
        exact hmass_y_pos.ne' hzero
      obtain ⟨w, hwb, hws⟩ := hne
      have hw_sub : ball w (s_χ k * r_a) ⊆ ball x₀ R_U := by
        intro z hzm
        rw [mem_ball, dist_eq_norm] at hzm hwb ⊢
        have heq : z - x₀ = (z - w) + (w - (x₀ + s_χ k • y)) + s_χ k • y := by abel
        rw [heq]
        calc ‖(z - w) + (w - (x₀ + s_χ k • y)) + s_χ k • y‖
            ≤ ‖z - w‖ + ‖w - (x₀ + s_χ k • y)‖ + ‖s_χ k • y‖ := by
                linarith [norm_add_le ((z - w) + (w - (x₀ + s_χ k • y))) (s_χ k • y),
                  norm_add_le (z - w) (w - (x₀ + s_χ k • y))]
          _ < s_χ k * r_a + s_χ k * δ_y + s_χ k * ‖y‖ := by
                rw [norm_smul, Real.norm_of_nonneg hsk.le]; linarith
          _ ≤ s_χ k * (‖y‖ + r_b + 1) := by dsimp only [δ_y]; nlinarith [hsk]
          _ < R_U := hk_R
      have hw_in : w ∈ ball x₀ R_U := hw_sub (mem_ball_self (mul_pos hsk hra))
      have hClow := hlow_supp w hws hw_in (s_χ k * r_a) (mul_pos hsk hra) hw_sub
      have hw_cb : ball w (s_χ k * r_a) ⊆ ball (x₀ + s_χ k • y) (s_χ k * r_b) := by
        intro z hzm
        rw [mem_ball, dist_eq_norm] at hzm hwb ⊢
        have heq : z - (x₀ + s_χ k • y) = (z - w) + (w - (x₀ + s_χ k • y)) := by abel
        rw [heq]
        calc ‖(z - w) + (w - (x₀ + s_χ k • y))‖ ≤ ‖z - w‖ + ‖w - (x₀ + s_χ k • y)‖ := norm_add_le _ _
          _ < s_χ k * r_a + s_χ k * δ_y := by linarith
          _ ≤ s_χ k * r_b := by dsimp only [δ_y]; nlinarith [hsk]
      have hlow_res : ENNReal.ofReal (Real.pi * r_a ^ 2) ≤
          surfaceVarifoldMass (D_seq (χ k)) (closedBall y r_b) := by
        calc ENNReal.ofReal (Real.pi * r_a ^ 2)
            = ENNReal.ofReal ((s_χ k)⁻¹ ^ 2) * ENNReal.ofReal (Real.pi * (s_χ k * r_a) ^ 2) := by
                rw [← ENNReal.ofReal_mul (sq_nonneg _)]
                congr 1; field_simp [hsk.ne']
          _ ≤ ENNReal.ofReal ((s_χ k)⁻¹ ^ 2) * surfaceVarifoldMass C_l (ball w (s_χ k * r_a)) :=
                mul_le_mul_right hClow _
          _ ≤ ENNReal.ofReal ((s_χ k)⁻¹ ^ 2) *
                surfaceVarifoldMass C_l (ball (x₀ + s_χ k • y) (s_χ k * r_b)) :=
                mul_le_mul_right (measure_mono hw_cb) _
          _ = surfaceVarifoldMass (D_seq (χ k)) (ball y r_b) := by
                rw [surfaceVarifoldMass_parabolicRescale_apply x₀ hsk isOpen_ball.measurableSet,
                  preimage_ball_parabolicRescale x₀ y hsk]
          _ ≤ surfaceVarifoldMass (D_seq (χ k)) (closedBall y r_b) :=
                measure_mono ball_subset_closedBall
      exact not_lt_of_ge hlow_res (hk_up.trans (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hb_lt))
    have ht : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.pi * t ^ 2)) (𝓝[<] ρ)
        (𝓝 (ENNReal.ofReal (Real.pi * ρ ^ 2))) :=
      ENNReal.tendsto_ofReal (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).const_mul Real.pi)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hρ] with t ht_mem
    have ht' : (t + ρ) / 2 ∈ Ioo t ρ := ⟨by linarith [ht_mem.2], by linarith [ht_mem.2]⟩
    have hlim_b : Tendsto ENNReal.ofReal (𝓝[<] (Real.pi * t ^ 2))
        (𝓝 (ENNReal.ofReal (Real.pi * t ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hb_le : ENNReal.ofReal (Real.pi * t ^ 2) ≤ surfaceVarifoldMass D_inf (closedBall y ((t + ρ) / 2)) := by
      refine le_of_tendsto hlim_b ?_
      filter_upwards [Ioo_mem_nhdsLT (show 0 < Real.pi * t ^ 2 by positivity [ht_mem.1])] with b hb
      exact hlt_cb t ((t + ρ) / 2) b ht_mem.1 ht'.1 hb.1 hb.2
    exact hb_le.trans (measure_mono (closedBall_subset_ball ht'.2))
  have h0_supp_D : (0 : E) ∈ (surfaceVarifoldMass D_inf).support := by
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro ρ hρ
    have hlt_cb : ∀ r_a r_b b : ℝ, 0 < r_a → r_a < r_b → 0 < b → b < Real.pi * r_a ^ 2 →
        ENNReal.ofReal b ≤ surfaceVarifoldMass D_inf (closedBall 0 r_b) := by
      intro r_a r_b b hra hrab _hb_pos hb_lt
      by_contra hbad
      push Not at hbad
      have hev_up := eventually_measure_compact_lt_of_vague_tendsto hD_conv.surfaceVarifoldMass
        (isCompact_closedBall 0 r_b) hbad
      have hev_R := (by simpa using hs_χ_zero.mul_const r_a :
          Tendsto (fun k ↦ s_χ k * r_a) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U)
      obtain ⟨k, hk_up, hk_R⟩ := (hev_up.and hev_R).exists
      have hsk : 0 < s_χ k := hs_χ_pos k
      have hClow := hlow_supp x₀ hx₀_supp (mem_ball_self hR_U) (s_χ k * r_a)
        (mul_pos hsk hra) (ball_subset_ball hk_R.le)
      have hlow_res : ENNReal.ofReal (Real.pi * r_a ^ 2) ≤
          surfaceVarifoldMass (D_seq (χ k)) (closedBall 0 r_b) := by
        calc ENNReal.ofReal (Real.pi * r_a ^ 2)
            = ENNReal.ofReal ((s_χ k)⁻¹ ^ 2) * ENNReal.ofReal (Real.pi * (s_χ k * r_a) ^ 2) := by
                rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; field_simp [hsk.ne']
          _ ≤ ENNReal.ofReal ((s_χ k)⁻¹ ^ 2) * surfaceVarifoldMass C_l (ball x₀ (s_χ k * r_a)) :=
                mul_le_mul_right hClow _
          _ = surfaceVarifoldMass (D_seq (χ k)) (ball 0 r_a) := by
                rw [surfaceVarifoldMass_parabolicRescale_apply x₀ hsk isOpen_ball.measurableSet,
                  preimage_ball_parabolicRescale x₀ 0 hsk, smul_zero, add_zero]
          _ ≤ surfaceVarifoldMass (D_seq (χ k)) (closedBall 0 r_b) :=
                measure_mono ((ball_subset_ball hrab.le).trans ball_subset_closedBall)
      exact not_lt_of_ge hlow_res (hk_up.trans (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hb_lt))
    have hρ' := half_pos hρ
    have hle := hlt_cb (ρ / 4) (ρ / 2) (Real.pi * (ρ / 4) ^ 2 / 2)
      (by linarith) (by linarith) (by positivity) (by nlinarith [Real.pi_pos, sq_pos_of_pos hρ'])
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
      (hle.trans (measure_mono (closedBall_subset_ball (by linarith))))
  have hD_unif : ∀ y ∈ (surfaceVarifoldMass D_inf).support, ∀ ρ : ℝ, 0 < ρ →
      surfaceVarifoldMass D_inf (ball y ρ) = ENNReal.ofReal ((Real.pi * ρ ^ 2) * 1) := by
    intro y hy ρ hρ
    rw [mul_one]
    refine le_antisymm ?_ (hD_low y hy ρ hρ)
    have hfin_y : surfaceVarifoldMass D_inf (ball y ρ) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
        (isCompact_closedBall y ρ).measure_lt_top).ne
    have hratio_le : ∀ T : ℝ, ρ < T →
        (surfaceVarifoldMass D_inf).real (ball y ρ) / (Real.pi * ρ ^ 2) ≤
          (T + ‖y‖ + 1) ^ 2 / T ^ 2 := by
      intro T hT
      have hT_pos : 0 < T := hρ.trans hT
      by_contra hbad
      push Not at hbad
      let a_val : ℝ := (surfaceVarifoldMass D_inf).real (ball y ρ) / (Real.pi * ρ ^ 2)
      let b_val : ℝ := (T + ‖y‖ + 1) ^ 2 / T ^ 2
      let mid : ℝ := (a_val + b_val) / 2
      have hmid_gt : b_val < mid := by dsimp only [mid]; linarith
      have hmid_lt : mid < a_val := by dsimp only [mid]; linarith
      have h1_lt : ENNReal.ofReal (mid * (Real.pi * ρ ^ 2)) < surfaceVarifoldMass D_inf (ball y ρ) := by
        rw [← ENNReal.ofReal_toReal hfin_y]
        refine (ENNReal.ofReal_lt_ofReal_iff (by
          have : 0 < b_val := by positivity [hT_pos]
          have : 0 < a_val := by linarith
          exact (div_pos_iff_of_pos_right (by positivity [hρ])).mp this)).mpr ?_
        have := mul_lt_mul_of_pos_right hmid_lt (by positivity [hρ] : 0 < Real.pi * ρ ^ 2)
        have ha_eq : a_val * (Real.pi * ρ ^ 2) = (surfaceVarifoldMass D_inf).real (ball y ρ) := by
          dsimp only [a_val]; field_simp [Real.pi_ne_zero, hρ.ne']
        dsimp only [Measure.real] at ha_eq ⊢; linarith
      have h2_gt : surfaceVarifoldMass D_inf (closedBall y T) <
          ENNReal.ofReal (mid * (Real.pi * T ^ 2)) := by
        have hcb_le : surfaceVarifoldMass D_inf (closedBall y T) ≤
            ENNReal.ofReal (Real.pi * (T + ‖y‖ + 1) ^ 2) := by
          by_contra hgt_cb
          push Not at hgt_cb
          have hfin0 : surfaceVarifoldMass D_inf (ball (0 : E) (T + ‖y‖ + 1)) ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
              (isCompact_closedBall 0 (T + ‖y‖ + 1)).measure_lt_top).ne
          have hlt0 : ENNReal.ofReal (Real.pi * (T + ‖y‖ + 1) ^ 2) <
              surfaceVarifoldMass D_inf (ball (0 : E) (T + ‖y‖ + 1)) :=
            hgt_cb.trans_le (measure_mono fun z hz ↦ by
              rw [mem_ball, dist_zero_right]
              rw [mem_closedBall, dist_eq_norm] at hz
              have heq : z = (z - y) + y := by abel
              rw [heq]; linarith [norm_add_le (z - y) y])
          have hr0 := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin0).mp hlt0
          let mid0 : ℝ := (Real.pi * (T + ‖y‖ + 1) ^ 2 +
            (surfaceVarifoldMass D_inf (ball (0 : E) (T + ‖y‖ + 1))).toReal) / 2
          have hmid0_gt : Real.pi * (T + ‖y‖ + 1) ^ 2 < mid0 := by dsimp only [mid0]; linarith
          have hmid0_lt : mid0 < (surfaceVarifoldMass D_inf (ball (0 : E) (T + ‖y‖ + 1))).toReal := by
            dsimp only [mid0]; linarith
          have hmid0_pos : 0 < mid0 := lt_trans (by positivity) hmid0_gt
          have hmid0_enn : ENNReal.ofReal mid0 < surfaceVarifoldMass D_inf (ball (0 : E) (T + ‖y‖ + 1)) :=
            (ENNReal.ofReal_lt_iff_lt_toReal hmid0_pos.le hfin0).mpr hmid0_lt
          have hev_cb := eventually_measure_open_gt_of_vague_tendsto' hD_conv.surfaceVarifoldMass
            (isOpen_ball (x := (0 : E)) (ε := T + ‖y‖ + 1)) hmid0_enn
          have hev_R := (by simpa using hs_χ_zero.mul_const (T + ‖y‖ + 1) :
              Tendsto (fun k ↦ s_χ k * (T + ‖y‖ + 1)) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U)
          have hden_ev : ∀ᶠ k in atTop,
              (surfaceVarifoldMass C_l).real (ball x₀ (s_χ k * (T + ‖y‖ + 1))) /
                (Real.pi * (s_χ k * (T + ‖y‖ + 1)) ^ 2) <
              mid0 / (Real.pi * (T + ‖y‖ + 1) ^ 2) := by
            have h1_lt_rhs : (1 : ℝ) < mid0 / (Real.pi * (T + ‖y‖ + 1) ^ 2) :=
              (one_lt_div (by positivity)).mpr hmid0_gt
            have hcomp : Tendsto (fun k ↦ s_χ k * (T + ‖y‖ + 1)) atTop (𝓝[>] 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by simpa using hs_χ_zero.mul_const (T + ‖y‖ + 1))
                (Eventually.of_forall fun k ↦ mul_pos (hs_χ_pos k) (by positivity))
            exact (hx₀_den1.comp hcomp).eventually (gt_mem_nhds h1_lt_rhs)
          obtain ⟨k, hk_cb, hk_R, hk_den⟩ := (hev_cb.and (hev_R.and hden_ev)).exists
          have hsk : 0 < s_χ k := hs_χ_pos k
          have hfin_k : surfaceVarifoldMass (D_seq (χ k)) (ball (0 : E) (T + ‖y‖ + 1)) ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
              (isCompact_closedBall 0 (T + ‖y‖ + 1)).measure_lt_top).ne
          have hresc : (surfaceVarifoldMass C_l).real (ball x₀ (s_χ k * (T + ‖y‖ + 1))) /
              (Real.pi * (s_χ k * (T + ‖y‖ + 1)) ^ 2) =
              (surfaceVarifoldMass (D_seq (χ k))).real (ball (0 : E) (T + ‖y‖ + 1)) /
                (Real.pi * (T + ‖y‖ + 1) ^ 2) := by
            rw [Measure.real, Measure.real,
              surfaceVarifoldMass_parabolicRescale_apply x₀ hsk isOpen_ball.measurableSet,
              preimage_ball_parabolicRescale x₀ 0 hsk, smul_zero, add_zero,
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
            field_simp [hsk.ne', Real.pi_ne_zero]
          rw [hresc, div_lt_div_iff_of_pos_right (by positivity)] at hk_den
          have hgt_k : mid0 < (surfaceVarifoldMass (D_seq (χ k)) (ball (0 : E) (T + ‖y‖ + 1))).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal hmid0_pos.le hfin_k).mp hk_cb
          exact not_lt_of_ge hgt_k.le (by simpa [Measure.real] using hk_den)
        refine hcb_le.trans_lt ?_
        refine (ENNReal.ofReal_lt_ofReal_iff (by
          have : 0 < b_val := by positivity [hT_pos]
          positivity)).mpr ?_
        have := mul_lt_mul_of_pos_right hmid_gt (by positivity [hT_pos] : 0 < Real.pi * T ^ 2)
        have hb_eq : b_val * (Real.pi * T ^ 2) = Real.pi * (T + ‖y‖ + 1) ^ 2 := by
          dsimp only [b_val]; field_simp [Real.pi_ne_zero, hT_pos.ne']
        linarith
      have hev1 := eventually_measure_open_gt_of_vague_tendsto' hD_conv.surfaceVarifoldMass isOpen_ball h1_lt
      have hev2 := eventually_measure_compact_lt_of_vague_tendsto hD_conv.surfaceVarifoldMass
        (isCompact_closedBall y T) h2_gt
      have hev_R := (by simpa using hs_χ_zero.mul_const (‖y‖ + T + 1) :
          Tendsto (fun k ↦ s_χ k * (‖y‖ + T + 1)) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U)
      obtain ⟨k, hk1, hk2, hk_R⟩ := (hev1.and (hev2.and hev_R)).exists
      have hsk : 0 < s_χ k := hs_χ_pos k
      have hsub_C : ball (x₀ + s_χ k • y) (s_χ k * T) ⊆ ball x₀ R_U := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz ⊢
        have heq : z - x₀ = (z - (x₀ + s_χ k • y)) + s_χ k • y := by abel
        rw [heq]
        calc ‖(z - (x₀ + s_χ k • y)) + s_χ k • y‖
            ≤ ‖z - (x₀ + s_χ k • y)‖ + ‖s_χ k • y‖ := norm_add_le _ _
          _ < s_χ k * T + s_χ k * ‖y‖ := by
              rw [norm_smul, Real.norm_of_nonneg hsk.le]; linarith
          _ ≤ s_χ k * (‖y‖ + T + 1) := by nlinarith [hsk]
          _ < R_U := hk_R
      have hmono_k := hmono (x₀ + s_χ k • y)
        (hsub_C (mem_ball_self (mul_pos hsk hT_pos))) (s_χ k * T) hsub_C
        (s_χ k * ρ) (s_χ k * T) (mul_pos hsk hρ) (mul_lt_mul_of_pos_left hT hsk) le_rfl
      have hresc_eq : ∀ t : ℝ, 0 < t →
          (surfaceVarifoldMass C_l).real (ball (x₀ + s_χ k • y) (s_χ k * t)) /
            (Real.pi * (s_χ k * t) ^ 2) =
          (surfaceVarifoldMass (D_seq (χ k))).real (ball y t) / (Real.pi * t ^ 2) := by
        intro t _
        rw [Measure.real, Measure.real,
          surfaceVarifoldMass_parabolicRescale_apply x₀ hsk isOpen_ball.measurableSet,
          preimage_ball_parabolicRescale x₀ y hsk,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
        field_simp [hsk.ne', Real.pi_ne_zero]
      rw [hresc_eq ρ hρ, hresc_eq T hT_pos] at hmono_k
      have hfin_k1 : surfaceVarifoldMass (D_seq (χ k)) (ball y ρ) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
          (isCompact_closedBall y ρ).measure_lt_top).ne
      have hfin_k2 : surfaceVarifoldMass (D_seq (χ k)) (closedBall y T) ≠ ⊤ :=
        (isCompact_closedBall y T).measure_lt_top.ne
      have hgt_k : mid < (surfaceVarifoldMass (D_seq (χ k))).real (ball y ρ) / (Real.pi * ρ ^ 2) := by
        rw [lt_div_iff₀ (by positivity [hρ]), Measure.real]
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by
          have : 0 < b_val := by positivity [hT_pos]
          positivity) hfin_k1).mp hk1
      have hlt_k : (surfaceVarifoldMass (D_seq (χ k))).real (ball y T) / (Real.pi * T ^ 2) < mid := by
        rw [div_lt_iff₀ (by positivity [hT_pos])]
        have h1 := (ENNReal.lt_ofReal_iff_toReal_lt hfin_k2).mp hk2
        have h2 := measureReal_mono (ball_subset_closedBall (x := y) (ε := T)) hfin_k2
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
  obtain ⟨P_l, hD_eq, _⟩ :=
    hD_stat.eq_markedArea_of_uniform_disks h0_supp_D zero_lt_one hD_unif
  rw [ENNReal.ofReal_one, one_smul] at hD_eq
  exact ⟨χ, P_l, hχ, hD_eq ▸ hD_conv⟩

/-- Helper: given a finite family of measures `C : Fin m₀ → Measure` satisfying the hypotheses
of `exists_plane_blowup_of_macro_limit_component`, extract a **common** subsequence `χ` and
plane assignment `P_of : Fin m₀ → SurfacePlane E` such that every `C l` rescales to
`(P_of l).markedArea`. -/
private theorem exists_common_plane_blowup_fin
    {m₀ : ℕ} {C : Fin m₀ → Measure (SurfaceVarifoldPoint E)} [∀ l, (C l).Regular]
    {x₀ : E} {R_U η_H : ℝ} {s : ℕ → ℝ}
    (hR_U : 0 < R_U) (hη_pos : 0 < η_H)
    (hs_pos : ∀ n, 0 < s n) (hs_zero : Tendsto s atTop (𝓝 0))
    (hstat : ∀ l, ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      tsupport Y ⊆ ball x₀ R_U → surfaceVarifoldFirstVariation (C l) Y = 0)
    (hmono : ∀ l, ∀ w ∈ ball x₀ R_U, ∀ R : ℝ, ball w R ⊆ ball x₀ R_U →
      ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ ≤ R →
        (surfaceVarifoldMass (C l)).real (ball w s₁) / (Real.pi * s₁ ^ 2) ≤
          (surfaceVarifoldMass (C l)).real (ball w s₂) / (Real.pi * s₂ ^ 2))
    (hub : ∀ l, ∀ z ∈ closedBall x₀ R_U, ∀ t ∈ Ioo (0 : ℝ) R_U,
      surfaceVarifoldMass (C l) (ball z t) ≤ ENNReal.ofReal (Real.pi * (1 + η_H) * t ^ 2))
    (hlow_supp : ∀ l, ∀ w ∈ (surfaceVarifoldMass (C l)).support, w ∈ ball x₀ R_U →
      ∀ t : ℝ, 0 < t → ball w t ⊆ ball x₀ R_U →
        ENNReal.ofReal (Real.pi * t ^ 2) ≤ surfaceVarifoldMass (C l) (ball w t))
    (hx₀_supp : ∀ l, x₀ ∈ (surfaceVarifoldMass (C l)).support)
    (hx₀_den1 : ∀ l, Tendsto (fun t : ℝ ↦ (surfaceVarifoldMass (C l)).real (ball x₀ t) / (Real.pi * t ^ 2))
      (𝓝[>] 0) (𝓝 1)) :
    ∀ k : ℕ, k ≤ m₀ →
      ∃ (χ : ℕ → ℕ) (P_of : ∀ l : Fin m₀, l.val < k → SurfacePlane E),
        StrictMono χ ∧
        ∀ (l : Fin m₀) (hl : l.val < k),
          VagueMeasureTendsto
            (fun n ↦ parabolicSurfaceVarifoldRescale x₀ (s (χ n)) (C l)) atTop (P_of l hl).markedArea := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨id, fun l hl ↦ (Nat.not_lt_zero _ hl).elim, strictMono_id, fun l hl ↦ (Nat.not_lt_zero _ hl).elim⟩
  | succ k ih =>
    obtain ⟨χ₁, P₁, hχ₁, hconv₁⟩ := ih (Nat.le_of_succ_le hk)
    let lk : Fin m₀ := ⟨k, hk⟩
    obtain ⟨χ₂, Pk, hχ₂, hconv₂⟩ :=
      exists_plane_blowup_of_macro_limit_component hR_U hη_pos
        (fun n ↦ hs_pos (χ₁ n)) (hs_zero.comp hχ₁.tendsto_atTop)
        (hstat lk) (hmono lk) (hub lk) (hlow_supp lk) (hx₀_supp lk) (hx₀_den1 lk)
    refine ⟨χ₁ ∘ χ₂, fun l hl ↦
      if h : l.val < k then P₁ l h else Pk, hχ₁.comp hχ₂, ?_⟩
    intro l hl
    by_cases h : l.val < k
    · simp only [dite_eq_left h]
      exact (hconv₁ l h).comp hχ₂.tendsto_atTop
    · simp only [dite_eq_right h]
      have heq : l = lk := Fin.ext (by dsimp only [lk]; omega)
      subst heq
      exact hconv₂

/-- **Distinct plane index extraction from a finite plane sum**:
if `C_W = ∑ P ∈ F, (n_Q P : ℝ≥0∞) • P.markedArea` and a family `C : Fin m₀ → Measure`
satisfies `C_W.restrict (ball x₀ R_U) = ∑ l, (C l).restrict (ball x₀ R_U)` and the
hypotheses of `macro_limit_components_stationary_unit_density`, then there exists a
plane assignment `P_of : Fin m₀ → SurfacePlane E` such that:
- `∑ l : Fin m₀, (P_of l).markedArea = ∑ P ∈ F₀, (n_Q P : ℝ≥0∞) • P.markedArea`
  (where `F₀ = F.filter (fun P ↦ P.val x₀ = x₀)`),
- for any two distinct planes `P₁, P₂ ∈ F₀` with `n_Q P₁ ≥ 1` and `n_Q P₂ ≥ 1`, there
  exist distinct indices `l₁ ≠ l₂` with `P_of l₁ = P₁` and `P_of l₂ = P₂`. -/
public theorem exists_distinct_plane_components_of_macro_limit
    {C_W : Measure (SurfaceVarifoldPoint E)}
    {m₀ : ℕ} {C : Fin m₀ → Measure (SurfaceVarifoldPoint E)} [∀ l, (C l).Regular]
    {F : Finset (SurfacePlane E)} {n_Q : SurfacePlane E → ℕ}
    {x₀ : E} {R_U η_H : ℝ}
    (hR_U : 0 < R_U) (hη_pos : 0 < η_H)
    (hCW : C_W = ∑ P ∈ F, (n_Q P : ℝ≥0∞) • P.markedArea)
    (hsum : C_W.restrict (Prod.fst ⁻¹' ball x₀ R_U) =
      ∑ l, (C l).restrict (Prod.fst ⁻¹' ball x₀ R_U))
    (hstat : ∀ l, ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      tsupport Y ⊆ ball x₀ R_U → surfaceVarifoldFirstVariation (C l) Y = 0)
    (hmono : ∀ l, ∀ w ∈ ball x₀ R_U, ∀ R : ℝ, ball w R ⊆ ball x₀ R_U →
      ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ ≤ R →
        (surfaceVarifoldMass (C l)).real (ball w s₁) / (Real.pi * s₁ ^ 2) ≤
          (surfaceVarifoldMass (C l)).real (ball w s₂) / (Real.pi * s₂ ^ 2))
    (hub : ∀ l, ∀ z ∈ closedBall x₀ R_U, ∀ t ∈ Ioo (0 : ℝ) R_U,
      surfaceVarifoldMass (C l) (ball z t) ≤ ENNReal.ofReal (Real.pi * (1 + η_H) * t ^ 2))
    (hlow_supp : ∀ l, ∀ w ∈ (surfaceVarifoldMass (C l)).support, w ∈ ball x₀ R_U →
      ∀ t : ℝ, 0 < t → ball w t ⊆ ball x₀ R_U →
        ENNReal.ofReal (Real.pi * t ^ 2) ≤ surfaceVarifoldMass (C l) (ball w t))
    (hx₀_supp : ∀ l, x₀ ∈ (surfaceVarifoldMass (C l)).support)
    (hx₀_den1 : ∀ l, Tendsto (fun t : ℝ ↦ (surfaceVarifoldMass (C l)).real (ball x₀ t) / (Real.pi * t ^ 2))
      (𝓝[>] 0) (𝓝 1))
    {P₁ P₂ : SurfacePlane E} (hPne : P₁ ≠ P₂)
    (hP₁ : P₁ ∈ F) (hP₂ : P₂ ∈ F)
    (hfix₁ : P₁.val x₀ = x₀) (hfix₂ : P₂.val x₀ = x₀)
    (hn₁ : 1 ≤ n_Q P₁) (hn₂ : 1 ≤ n_Q P₂) :
    ∃ (χ : ℕ → ℕ) (P_of : Fin m₀ → SurfacePlane E) (l₁ l₂ : Fin m₀),
      StrictMono χ ∧ l₁ ≠ l₂ ∧ P_of l₁ = P₁ ∧ P_of l₂ = P₂ ∧
      (∀ l, VagueMeasureTendsto
        (fun n ↦ parabolicSurfaceVarifoldRescale x₀ ((χ n + 1 : ℝ)⁻¹) (C l))
        atTop (P_of l).markedArea) := by
  classical
  let s : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by dsimp only [s]; positivity
  have hs_zero : Tendsto s atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [s, one_div] using h
  obtain ⟨χ, P_raw, hχ, hconv_raw⟩ :=
    exists_common_plane_blowup_fin hR_U hη_pos hs_pos hs_zero hstat hmono hub hlow_supp
      hx₀_supp hx₀_den1 m₀ le_rfl
  let P_of : Fin m₀ → SurfacePlane E := fun l ↦ P_raw l l.isLt
  have hconv : ∀ l, VagueMeasureTendsto
      (fun n ↦ parabolicSurfaceVarifoldRescale x₀ (s (χ n)) (C l)) atTop (P_of l).markedArea :=
    fun l ↦ hconv_raw l l.isLt
  let F₀ : Finset (SurfacePlane E) := F.filter (fun P ↦ P.val x₀ = x₀)
  have hP_fin : ∀ P : SurfacePlane E, IsFiniteMeasureOnCompacts P.markedArea := fun P ↦
    ⟨fun K hK ↦ by
      obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_ball 0
      let R' : ℝ := max R 1
      have hR'_pos : 0 < R' := by positivity
      calc P.markedArea K ≤ P.markedArea (Prod.fst ⁻¹' ball (0 : E) R') :=
            measure_mono (fun p hp ↦ ball_subset_ball (le_max_left _ _) (hR ⟨p, hp, rfl⟩))
        _ = P.area (ball (0 : E) R') := by
            have hf1 : Measurable (fun y : E ↦ (y, P)) := measurable_id.prodMk measurable_const
            rw [SurfacePlane.markedArea, Measure.map_apply hf1 (isOpen_ball.measurableSet.preimage measurable_fst)]
            rfl
        _ = ENNReal.ofReal (Real.pi * R' ^ 2) := P.area_ball hR'_pos.le
        _ < ⊤ := ENNReal.ofReal_lt_top⟩
  have hplane_shift : ∀ P : SurfacePlane E, P.val x₀ = x₀ →
      ∀ r : ℝ, 0 < r → parabolicSurfaceVarifoldRescale x₀ r P.markedArea = P.markedArea := by
    intro P hPx r hr
    obtain ⟨L, _, hLP⟩ := P.property
    have hx₀L : x₀ ∈ L := by rw [← Submodule.starProjection_eq_self_iff, hLP]; exact hPx
    have htr : ∀ B : Set E, MeasurableSet B →
        P.area ((fun z : E ↦ z + x₀) ⁻¹' B) = P.area B := by
      intro B hB
      have hset : (fun z : E ↦ z + x₀) ⁻¹' {x : E | P.val x = x} = {x : E | P.val x = x} := by
        ext z
        simp only [mem_preimage, mem_ofPred_eq, map_add, hPx]
        exact ⟨fun h ↦ add_right_cancel h, fun h ↦ congrArg (· + x₀) h⟩
      have hS_meas : MeasurableSet {x : E | P.val x = x} :=
        (isClosed_eq P.val.continuous continuous_id).measurableSet
      rw [SurfacePlane.area, Measure.restrict_apply (hB.preimage (by fun_prop)),
        Measure.restrict_apply hB]
      have hinter_eq : (fun z : E ↦ z + x₀) ⁻¹' B ∩ {x : E | P.val x = x} =
          (fun z : E ↦ z + x₀) ⁻¹' (B ∩ {x : E | P.val x = x}) := by
        rw [preimage_inter, hset]
      rw [hinter_eq]
      have hiso : Isometry (fun z : E ↦ z + x₀) := isometry_add_right x₀
      have hmap : Measure.map (fun z : E ↦ z + x₀) (μHE[2] : Measure E) = (μHE[2] : Measure E) := by
        have := hiso.map_euclideanHausdorffMeasure (d := 2)
        have hrange : range (fun z : E ↦ z + x₀) = Set.univ := by
          ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y - x₀, sub_add_cancel y x₀⟩⟩
        rw [hrange, Measure.restrict_univ] at this
        exact this
      rw [← Measure.map_apply (by fun_prop) (hB.inter hS_meas), hmap]
    have h1 : parabolicSurfaceVarifoldRescale x₀ r P.markedArea =
        parabolicSurfaceVarifoldRescale 0 r (parabolicSurfaceVarifoldRescale x₀ 1 P.markedArea) := by
      let g₁ : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ ((1 : ℝ)⁻¹ • (p.1 - x₀), p.2)
      let g₂ : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (r⁻¹ • (p.1 - 0), p.2)
      let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (r⁻¹ • (p.1 - x₀), p.2)
      have hg₁ : Measurable g₁ := by fun_prop
      have hg₂ : Measurable g₂ := by fun_prop
      have hcomp : g₂ ∘ g₁ = g := by funext ⟨x, Q⟩; ext <;> simp [g₁, g₂, g]
      change ENNReal.ofReal (r⁻¹ ^ 2) • Measure.map g P.markedArea =
        ENNReal.ofReal (r⁻¹ ^ 2) • Measure.map g₂ (ENNReal.ofReal ((1 : ℝ)⁻¹ ^ 2) • Measure.map g₁ P.markedArea)
      simp only [inv_one, one_pow, ENNReal.ofReal_one, one_smul]
      rw [Measure.map_map hg₂ hg₁, hcomp]
    have h2 : parabolicSurfaceVarifoldRescale x₀ 1 P.markedArea = P.markedArea := by
      ext A hA
      have hf1 : Measurable (fun y : E ↦ (y, P)) := measurable_id.prodMk measurable_const
      have hg₁ : Measurable (fun p : SurfaceVarifoldPoint E ↦ (p.1 - x₀, p.2)) := by fun_prop
      rw [parabolicSurfaceVarifoldRescale, inv_one, one_pow, ENNReal.ofReal_one, one_smul]
      simp only [one_smul]
      rw [Measure.map_apply hg₁ hA, SurfacePlane.markedArea, Measure.map_apply hf1 (hg₁ hA),
        Measure.map_apply hf1 hA]
      have hpre : (fun y : E ↦ (y, P)) ⁻¹' ((fun p : SurfaceVarifoldPoint E ↦ (p.1 - x₀, p.2)) ⁻¹' A) =
          (fun z : E ↦ z - x₀) ⁻¹' ((fun y : E ↦ (y, P)) ⁻¹' A) := by ext y; simp
      rw [hpre]
      have hsub := htr ((fun z : E ↦ z - x₀) ⁻¹' ((fun y : E ↦ (y, P)) ⁻¹' A)) (by
        exact (hf1 hA).preimage (by fun_prop))
      have hcancel : (fun z : E ↦ z + x₀) ⁻¹' ((fun z : E ↦ z - x₀) ⁻¹' ((fun y : E ↦ (y, P)) ⁻¹' A)) =
          (fun y : E ↦ (y, P)) ⁻¹' A := by ext y; simp
      rw [hcancel] at hsub
      exact hsub.symm
    rw [h1, h2]
    exact P.parabolicSurfaceVarifoldRescale_markedArea hr
  have hCW_rescale : ∀ f : SurfaceVarifoldPoint E → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ ∫ p, f p ∂(parabolicSurfaceVarifoldRescale x₀ (s (χ n)) C_W))
        atTop (𝓝 (∫ p, f p ∂(∑ P ∈ F₀, (n_Q P : ℝ≥0∞) • P.markedArea))) := by
    intro f hf hc
    obtain ⟨R_f, _, hR_f⟩ : ∃ R_f : ℝ, 0 < R_f ∧ Prod.fst '' tsupport f ⊆ ball (0 : E) R_f := by
      obtain ⟨R, hR⟩ := (hc.image continuous_fst).isBounded.subset_ball 0
      exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
    have hev_eq : ∀ᶠ n in atTop,
        ∫ p, f p ∂(parabolicSurfaceVarifoldRescale x₀ (s (χ n)) C_W) =
          ∫ p, f p ∂(∑ P ∈ F₀, (n_Q P : ℝ≥0∞) • P.markedArea) := by
      have hev_disj : ∀ P ∈ F, P.val x₀ ≠ x₀ →
          ∀ᶠ n in atTop, ∀ p ∈ tsupport f,
            P.val (x₀ + s (χ n) • p.1) ≠ x₀ + s (χ n) • p.1 := by
        intro P _ hPne
        have hopen := (isClosed_eq P.val.continuous continuous_id).isOpen_compl
        obtain ⟨ε_P, hε_P_pos, hε_P⟩ := Metric.isOpen_iff.mp hopen x₀ hPne
        filter_upwards [(by simpa using (hs_zero.comp hχ.tendsto_atTop).mul_const R_f :
            Tendsto (fun n ↦ s (χ n) * R_f) atTop (𝓝 0)).eventually (gt_mem_nhds hε_P_pos)] with n hn p hp
        refine hε_P ?_
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hs_pos (χ n)).le]
        have hp_lt : ‖p.1‖ < R_f := by
          simpa [mem_ball, dist_zero_right] using hR_f ⟨p, hp, rfl⟩
        exact (mul_lt_mul_of_pos_left hp_lt (hs_pos (χ n))).trans hn
      have hev_all : ∀ᶠ n in atTop, ∀ P ∈ F, P.val x₀ ≠ x₀ →
          ∀ p ∈ tsupport f, P.val (x₀ + s (χ n) • p.1) ≠ x₀ + s (χ n) • p.1 :=
        F.eventually_all.mpr fun P hP ↦
          if h : P.val x₀ = x₀ then Eventually.of_forall fun _ hne ↦ (hne h).elim
          else (hev_disj P hP h).mono fun _ hn _ ↦ hn
      filter_upwards [hev_all] with n hn
      rw [hCW]
      have hresc_sum : parabolicSurfaceVarifoldRescale x₀ (s (χ n)) (∑ P ∈ F, (n_Q P : ℝ≥0∞) • P.markedArea) =
          ∑ P ∈ F, (n_Q P : ℝ≥0∞) • parabolicSurfaceVarifoldRescale x₀ (s (χ n)) P.markedArea := by
        ext A hA
        have hg : Measurable (fun p : SurfaceVarifoldPoint E ↦ ((s (χ n))⁻¹ • (p.1 - x₀), p.2)) :=
          (((continuous_fst.sub continuous_const).const_smul (s (χ n))⁻¹).prodMk continuous_snd).measurable
        rw [parabolicSurfaceVarifoldRescale, smul_apply, smul_eq_mul,
          Measure.map_apply hg hA, sum_apply, Finset.mul_sum, sum_apply]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
          parabolicSurfaceVarifoldRescale, smul_apply, smul_eq_mul,
          Measure.map_apply hg hA, mul_left_comm]
      rw [hresc_sum]
      have hint_P : ∀ P ∈ F, Integrable f
          ((n_Q P : ℝ≥0∞) • parabolicSurfaceVarifoldRescale x₀ (s (χ n)) P.markedArea) := fun P _ ↦ by
        let _ : IsFiniteMeasureOnCompacts P.markedArea := hP_fin P
        let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale x₀ (hs_pos (χ n)) P.markedArea
        exact (hf.integrable_of_hasCompactSupport hc).smul_measure (ENNReal.natCast_ne_top (n_Q P))
      have hint_F₀ : ∀ P ∈ F₀, Integrable f ((n_Q P : ℝ≥0∞) • P.markedArea) := fun P _ ↦ by
        let _ : IsFiniteMeasureOnCompacts P.markedArea := hP_fin P
        exact (hf.integrable_of_hasCompactSupport hc).smul_measure (ENNReal.natCast_ne_top (n_Q P))
      rw [integral_finsetSum_measure hint_P, integral_finsetSum_measure hint_F₀]
      rw [← Finset.sum_filter_add_sum_filter_not F (fun P ↦ P.val x₀ = x₀)]
      have htail_zero : ∑ P ∈ F.filter (fun P ↦ ¬ P.val x₀ = x₀),
          ∫ p, f p ∂((n_Q P : ℝ≥0∞) • parabolicSurfaceVarifoldRescale x₀ (s (χ n)) P.markedArea) = 0 := by
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        obtain ⟨hPF, hPne⟩ := Finset.mem_filter.mp hP
        have hzero_f : ∀ᵐ p ∂((n_Q P : ℝ≥0∞) • parabolicSurfaceVarifoldRescale x₀ (s (χ n)) P.markedArea),
            f p = 0 := by
          let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E :=
            fun p ↦ ((s (χ n))⁻¹ • (p.1 - x₀), p.2)
          have hg : Measurable g :=
            (((continuous_fst.sub continuous_const).const_smul (s (χ n))⁻¹).prodMk continuous_snd).measurable
          rw [ae_iff]
          have hmeas_ne : MeasurableSet {p : SurfaceVarifoldPoint E | f p ≠ 0} :=
            (isOpen_ne_fun hf continuous_const).measurableSet
          rw [smul_apply, smul_eq_mul, parabolicSurfaceVarifoldRescale, smul_apply, smul_eq_mul,
            Measure.map_apply hg hmeas_ne]
          have hP_null : P.markedArea (g ⁻¹' {p | f p ≠ 0}) = 0 := by
            have hf1 : Measurable (fun y : E ↦ (y, P)) := measurable_id.prodMk measurable_const
            rw [SurfacePlane.markedArea, Measure.map_apply hf1 (hg hmeas_ne)]
            have hdisj : Disjoint ((fun y : E ↦ (y, P)) ⁻¹' (g ⁻¹' {p | f p ≠ 0})) {y : E | P.val y = y} := by
              refine Set.disjoint_left.mpr fun y hy hPy ↦ ?_
              have hmem : g (y, P) ∈ tsupport f := subset_tsupport _ hy
              have hbad := hn P hPF hPne (g (y, P)) hmem
              have heq_y : x₀ + s (χ n) • (g (y, P)).1 = y := by
                change x₀ + s (χ n) • ((s (χ n))⁻¹ • (y - x₀)) = y
                rw [smul_inv_smul₀ (hs_pos (χ n)).ne']; abel
              rw [heq_y] at hbad
              exact hbad hPy
            have hsub_compl : (fun y : E ↦ (y, P)) ⁻¹' (g ⁻¹' {p | f p ≠ 0}) ⊆ ({y : E | P.val y = y})ᶜ :=
              fun y hy hPy ↦ Set.disjoint_left.mp hdisj hy hPy
            exact measure_mono_null hsub_compl (by
              have hmeas_c : MeasurableSet ({y : E | P.val y = y}ᶜ) :=
                (isClosed_eq P.val.continuous continuous_id).isOpen_compl.measurableSet
              rw [SurfacePlane.area, Measure.restrict_apply hmeas_c, compl_inter_self, measure_empty])
          rw [hP_null, mul_zero, mul_zero]
        rw [integral_congr_ae hzero_f, integral_zero]
      rw [htail_zero, add_zero]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      have hPx : P.val x₀ = x₀ := (Finset.mem_filter.mp hP).2
      rw [hplane_shift P hPx (s (χ n)) (hs_pos (χ n))]
    exact tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm)
  have hsum_planes : ∑ l : Fin m₀, (P_of l).markedArea =
      ∑ P ∈ F₀, (n_Q P : ℝ≥0∞) • P.markedArea := by
    let _ : ∀ l : Fin m₀, IsFiniteMeasureOnCompacts (P_of l).markedArea := fun l ↦ hP_fin (P_of l)
    let _ : ∀ P : SurfacePlane E, IsFiniteMeasureOnCompacts P.markedArea := hP_fin
    let _ : IsFiniteMeasureOnCompacts (∑ l : Fin m₀, (P_of l).markedArea) :=
      ⟨fun K hK ↦ by rw [sum_apply]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ hK.measure_lt_top⟩
    let _ : IsFiniteMeasureOnCompacts (∑ P ∈ F₀, (n_Q P : ℝ≥0∞) • P.markedArea) :=
      ⟨fun K hK ↦ by
        rw [sum_apply]
        exact ENNReal.sum_lt_top.mpr fun P _ ↦ by
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n_Q P)) hK.measure_lt_top⟩
    have hres := restrict_eq_of_integral_eq_on_open
      (μ := ∑ l : Fin m₀, (P_of l).markedArea)
      (ν := ∑ P ∈ F₀, (n_Q P : ℝ≥0∞) • P.markedArea)
      isOpen_univ ?_
    · simpa only [Measure.restrict_univ] using hres
    · intro f hf hc _
      have hlim_lhs : Tendsto
          (fun n ↦ ∫ p, f p ∂(parabolicSurfaceVarifoldRescale x₀ (s (χ n)) C_W))
          atTop (𝓝 (∑ l : Fin m₀, ∫ p, f p ∂(P_of l).markedArea)) := by
        obtain ⟨R_f, _, hR_f⟩ : ∃ R_f : ℝ, 0 < R_f ∧ Prod.fst '' tsupport f ⊆ ball (0 : E) R_f := by
          obtain ⟨R, hR⟩ := (hc.image continuous_fst).isBounded.subset_ball 0
          exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
        have hev_sum : ∀ᶠ n in atTop,
            ∫ p, f p ∂(parabolicSurfaceVarifoldRescale x₀ (s (χ n)) C_W) =
              ∑ l : Fin m₀, ∫ p, f p ∂(parabolicSurfaceVarifoldRescale x₀ (s (χ n)) (C l)) := by
          filter_upwards [(by simpa using (hs_zero.comp hχ.tendsto_atTop).mul_const R_f :
              Tendsto (fun n ↦ s (χ n) * R_f) atTop (𝓝 0)).eventually (gt_mem_nhds hR_U)] with n hn
          have hres_n : (parabolicSurfaceVarifoldRescale x₀ (s (χ n)) C_W).restrict (Prod.fst ⁻¹' ball (0 : E) R_f) =
              ∑ l : Fin m₀, (parabolicSurfaceVarifoldRescale x₀ (s (χ n)) (C l)).restrict (Prod.fst ⁻¹' ball (0 : E) R_f) := by
            let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E :=
              fun p ↦ ((s (χ n))⁻¹ • (p.1 - x₀), p.2)
            have hg : Measurable g :=
              (((continuous_fst.sub continuous_const).const_smul (s (χ n))⁻¹).prodMk continuous_snd).measurable
            have hpre_sub : g ⁻¹' (Prod.fst ⁻¹' ball (0 : E) R_f) ⊆ Prod.fst ⁻¹' ball x₀ R_U := by
              intro p hp
              have h1 : p.1 ∈ ball x₀ (s (χ n) * R_f) := by
                have hmem : (s (χ n))⁻¹ • (p.1 - x₀) ∈ ball (0 : E) R_f := hp
                rw [mem_ball, dist_zero_right, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos (χ n)).le)] at hmem
                rw [mem_ball, dist_eq_norm]
                have hmul := mul_lt_mul_of_pos_left hmem (hs_pos (χ n))
                rwa [← mul_assoc, mul_inv_cancel₀ (hs_pos (χ n)).ne', one_mul] at hmul
              exact ball_subset_ball hn.le h1
            have hU : MeasurableSet (Prod.fst ⁻¹' ball (0 : E) R_f : Set (SurfaceVarifoldPoint E)) :=
              isOpen_ball.measurableSet.preimage measurable_fst
            ext B hB
            rw [Measure.restrict_apply hB, parabolicSurfaceVarifoldRescale, smul_apply, smul_eq_mul,
              Measure.map_apply hg (hB.inter hU), preimage_inter]
            have hCW_eq : C_W (g ⁻¹' B ∩ g ⁻¹' (Prod.fst ⁻¹' ball (0 : E) R_f)) =
                C_W.restrict (Prod.fst ⁻¹' ball x₀ R_U) (g ⁻¹' B ∩ g ⁻¹' (Prod.fst ⁻¹' ball (0 : E) R_f)) := by
              rw [Measure.restrict_apply ((hg hB).inter (hg hU)),
                inter_eq_left.mpr (inter_subset_right.trans hpre_sub)]
            rw [hCW_eq, hsum, sum_apply, Finset.mul_sum, sum_apply]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Measure.restrict_apply ((hg hB).inter (hg hU)),
              inter_eq_left.mpr (inter_subset_right.trans hpre_sub),
              Measure.restrict_apply hB, parabolicSurfaceVarifoldRescale, smul_apply, smul_eq_mul,
              Measure.map_apply hg (hB.inter hU), preimage_inter]
          have hzero_on : ∀ μ : Measure (SurfaceVarifoldPoint E),
              ∫ p, f p ∂μ = ∫ p, f p ∂(μ.restrict (Prod.fst ⁻¹' ball (0 : E) R_f)) := fun μ ↦ by
            rw [← integral_indicator (isOpen_ball.measurableSet.preimage measurable_fst)]
            congr 1; ext p
            by_cases hp : p ∈ (Prod.fst ⁻¹' ball (0 : E) R_f : Set (SurfaceVarifoldPoint E))
            · simp [indicator_of_mem hp]
            · simp [indicator_of_notMem hp,
                image_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hR_f ⟨p, hm, rfl⟩))]
          rw [hzero_on, hres_n]
          have hint_l : ∀ l ∈ (Finset.univ : Finset (Fin m₀)),
              Integrable f ((parabolicSurfaceVarifoldRescale x₀ (s (χ n)) (C l)).restrict
                (Prod.fst ⁻¹' ball (0 : E) R_f)) := fun l _ ↦ by
            let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale x₀ (hs_pos (χ n)) (C l)
            exact (hf.integrable_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
          rw [integral_finsetSum_measure hint_l]
          exact Finset.sum_congr rfl fun l _ ↦ (hzero_on _).symm
        exact (tendsto_finsetSum Finset.univ fun l _ ↦ hconv l f hf hc).congr'
          (hev_sum.mono fun _ h ↦ h.symm)
      have heq_int := tendsto_nhds_unique hlim_lhs (hCW_rescale f hf hc)
      have hint_lhs : ∀ l ∈ (Finset.univ : Finset (Fin m₀)), Integrable f (P_of l).markedArea :=
        fun l _ ↦ hf.integrable_of_hasCompactSupport hc
      rw [integral_finsetSum_measure hint_lhs, heq_int]
  have hmem_of : ∀ P ∈ F₀, 1 ≤ n_Q P → ∃ l : Fin m₀, P_of l = P := by
    intro P hPF₀ hnP
    by_contra hnone
    push Not at hnone
    let bad : Finset (SurfacePlane E) := Finset.univ.image P_of
    have hP_not_bad : P ∉ bad := by
      intro hmem
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmem
      exact hnone l hl
    have hopen' : IsOpen ((Set.univ : Set E) ×ˢ (badᶜ : Set (SurfacePlane E))) :=
      isOpen_univ.prod bad.finite_toSet.isClosed.isOpen_compl
    have hlhs_zero : (∑ l : Fin m₀, (P_of l).markedArea)
        ((Set.univ : Set E) ×ˢ (badᶜ : Set (SurfacePlane E))) = 0 := by
      rw [sum_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hf1 : Measurable (fun y : E ↦ (y, P_of l)) := measurable_id.prodMk measurable_const
      rw [SurfacePlane.markedArea, Measure.map_apply hf1 hopen'.measurableSet]
      have hemp : (fun y : E ↦ (y, P_of l)) ⁻¹' ((Set.univ : Set E) ×ˢ (badᶜ : Set (SurfacePlane E))) = ∅ := by
        ext y
        simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_compl_iff, mem_empty_iff_false,
          iff_false, not_not]
        exact Finset.mem_image_of_mem P_of (Finset.mem_univ l)
      rw [hemp, measure_empty]
    have hrhs_pos : 0 < (∑ Q ∈ F₀, (n_Q Q : ℝ≥0∞) • Q.markedArea)
        ((Set.univ : Set E) ×ˢ (badᶜ : Set (SurfacePlane E))) := by
      rw [sum_apply]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun Q : SurfacePlane E ↦
        ((n_Q Q : ℝ≥0∞) • Q.markedArea) ((Set.univ : Set E) ×ˢ (badᶜ : Set (SurfacePlane E))))
        (fun _ _ ↦ bot_le) hPF₀)
      rw [smul_apply, smul_eq_mul]
      have hf1 : Measurable (fun y : E ↦ (y, P)) := measurable_id.prodMk measurable_const
      rw [SurfacePlane.markedArea, Measure.map_apply hf1 hopen'.measurableSet]
      have huniv : (fun y : E ↦ (y, P)) ⁻¹' ((Set.univ : Set E) ×ˢ (badᶜ : Set (SurfacePlane E))) = Set.univ := by
        ext y; simp [hP_not_bad]
      rw [huniv]
      have hP_pos : 0 < P.area Set.univ := by
        calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.pi * 1 ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
          _ = P.area (ball (0 : E) 1) := (P.area_ball zero_le_one).symm
          _ ≤ P.area Set.univ := measure_mono (subset_univ _)
      exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr (by omega)) hP_pos.ne'
    rw [hsum_planes] at hlhs_zero
    exact hrhs_pos.ne' hlhs_zero
  obtain ⟨l₁, hl₁⟩ := hmem_of P₁ (Finset.mem_filter.mpr ⟨hP₁, hfix₁⟩) hn₁
  obtain ⟨l₂, hl₂⟩ := hmem_of P₂ (Finset.mem_filter.mpr ⟨hP₂, hfix₂⟩) hn₂
  have hne : l₁ ≠ l₂ := fun heq ↦ hPne (hl₁.symm.trans (heq ▸ hl₂))
  exact ⟨χ, P_of, l₁, l₂, hχ, hne, hl₁, hl₂, hconv⟩

end MacroLimitPlaneBlowup

end LeanGeometry.Ilmanen1995
