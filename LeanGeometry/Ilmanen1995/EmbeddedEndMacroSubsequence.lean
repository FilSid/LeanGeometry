module

public import LeanGeometry.Ilmanen1995.EmbeddedEndOperatorTilt
public import LeanGeometry.Ilmanen1995.BlowupAtlasMacroComponents
public import LeanGeometry.Ilmanen1995.VagueCompactness
public import LeanGeometry.Ilmanen1995.VagueLocalMassBounds
import all LeanGeometry.Ilmanen1995.EmbeddedEndOperatorTilt
import all LeanGeometry.Ilmanen1995.EmbeddedEndTransverseGraphs
import all LeanGeometry.Ilmanen1995.BlowupAtlasMacroComponents
import all LeanGeometry.Ilmanen1995.BlowupAtlasRadialPunctureFilling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Theorem 2 Assembly (Ilmanen 1995, Part 7)

Assembles the macroscopic unit-component extraction along any spatial blowup
sequence `r n → 0⁺` at an isolated concentration point `q ∈ Q` using
`BlowupAtlasMacroComponents.exists_macro_unit_components`,
`EmbeddedEndTransverseGraphs`, and `EmbeddedEndOperatorTilt`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section MacroAlongBlowupSequence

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
/-- Preimage of a ball under `z ↦ r⁻¹ • (z - q)` is the rescaled ball centered at `q + r • x₀`. -/
private theorem preimage_ball_parabolicRescale (q x₀ : E) {r s : ℝ} (hr : 0 < r) :
    (fun z : E ↦ r⁻¹ • (z - q)) ⁻¹' ball x₀ s = ball (q + r • x₀) (r * s) := by
  ext z
  simp only [mem_preimage, mem_ball, dist_eq_norm]
  have hsub : r⁻¹ • (z - q) - x₀ = r⁻¹ • (z - (q + r • x₀)) := by
    calc r⁻¹ • (z - q) - x₀ = r⁻¹ • (z - q) - r⁻¹ • (r • x₀) := by
          rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      _ = r⁻¹ • ((z - q) - r • x₀) := (smul_sub r⁻¹ (z - q) (r • x₀)).symm
      _ = r⁻¹ • (z - (q + r • x₀)) := by congr 1; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  constructor
  · intro h
    calc ‖z - (q + r • x₀)‖ = r * (r⁻¹ * ‖z - (q + r • x₀)‖) := by field_simp [hr.ne']
      _ < r * s := mul_lt_mul_of_pos_left h hr
  · intro h
    calc r⁻¹ * ‖z - (q + r • x₀)‖ < r⁻¹ * (r * s) :=
          mul_lt_mul_of_pos_left h (inv_pos.mpr hr)
      _ = s := by field_simp [hr.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Preimage of a closed ball under `z ↦ r⁻¹ • (z - q)` is the rescaled closed ball. -/
private theorem preimage_closedBall_parabolicRescale (q x₀ : E) {r s : ℝ} (hr : 0 < r) :
    (fun z : E ↦ r⁻¹ • (z - q)) ⁻¹' closedBall x₀ s = closedBall (q + r • x₀) (r * s) := by
  ext z
  simp only [mem_preimage, mem_closedBall, dist_eq_norm]
  have hsub : r⁻¹ • (z - q) - x₀ = r⁻¹ • (z - (q + r • x₀)) := by
    calc r⁻¹ • (z - q) - x₀ = r⁻¹ • (z - q) - r⁻¹ • (r • x₀) := by
          rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      _ = r⁻¹ • ((z - q) - r • x₀) := (smul_sub r⁻¹ (z - q) (r • x₀)).symm
      _ = r⁻¹ • (z - (q + r • x₀)) := by congr 1; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  constructor
  · intro h
    calc ‖z - (q + r • x₀)‖ = r * (r⁻¹ * ‖z - (q + r • x₀)‖) := by field_simp [hr.ne']
      _ ≤ r * s := mul_le_mul_of_nonneg_left h hr.le
  · intro h
    calc r⁻¹ * ‖z - (q + r • x₀)‖ ≤ r⁻¹ * (r * s) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
      _ = s := by field_simp [hr.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every rescaled ball `closedBall (q + r • x₀) (2 * (a₀ * r))` with `‖x₀‖ = 1`
and `a₀ ∈ (0, 1 / 16)` lies inside the punctured ball `ball q (2 * r) \ {q}`. -/
private theorem closedBall_macro_subset_punctured_ball
    (q x₀ : E) {r a₀ : ℝ} (hr : 0 < r) (hx₀ : ‖x₀‖ = 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) (1 / 16)) :
    closedBall (q + r • x₀) (2 * (a₀ * r)) ⊆ ball q (2 * r) \ {q} := by
  intro z hz
  have hdz : ‖z - (q + r • x₀)‖ ≤ 2 * a₀ * r := by
    have := mem_closedBall.mp hz
    rw [dist_eq_norm] at this
    linarith
  have hnorm_rx : ‖r • x₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hx₀, mul_one]
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    calc ‖z - q‖ = ‖(z - (q + r • x₀)) + r • x₀‖ := by congr 1; abel
      _ ≤ ‖z - (q + r • x₀)‖ + ‖r • x₀‖ := norm_add_le _ _
      _ ≤ 2 * a₀ * r + r := add_le_add hdz hnorm_rx.le
      _ < 2 * r := by nlinarith [ha₀.2]
  · intro heq
    rw [mem_singleton_iff] at heq
    rw [heq] at hdz
    have heq_norm : ‖q - (q + r • x₀)‖ = r := by
      have : q - (q + r • x₀) = -(r • x₀) := by abel
      rw [this, norm_neg, hnorm_rx]
    nlinarith [ha₀.2]

/-- Transfer the 4 macroscopic ball-mass inequalities needed by
`BlowupAtlasMacroComponents.exists_macro_unit_components` from a limit cone `C_W`
having exact ball mass `m₀ * π * s²` on `ball x₀ s` (`s ∈ (0, 4 * a₀)`) to the
unscaled varifold `W` at `(q + r n • x₀, a₀ * r n)` for all sufficiently large `n`. -/
private theorem eventually_macro_mass_bounds_of_vague_tendsto
    {W C_W : Measure (SurfaceVarifoldPoint E)} [W.Regular] [C_W.Regular]
    {q x₀ : E} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    {m₀ : ℕ} {a₀ δ_sl : ℝ} (hm₀ : 0 < m₀) (ha₀ : 0 < a₀) (hδ_sl : δ_sl ∈ Ioo (0 : ℝ) 1)
    (hMass : ∀ s ∈ Ioo (0 : ℝ) (4 * a₀),
      surfaceVarifoldMass C_W (ball x₀ s) = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2)) :
    ∀ᶠ n in atTop,
      let p_n := q + r n • x₀
      let a_n := a₀ * r n
      surfaceVarifoldMass W (closedBall p_n (2 * a_n)) <
        ENNReal.ofReal (Real.pi * (4 * (m₀ : ℝ) + 1 / 2) * a_n ^ 2) ∧
      surfaceVarifoldMass W (closedBall p_n a_n) <
        ENNReal.ofReal ((Real.pi * (m₀ : ℝ) + δ_sl) * a_n ^ 2) ∧
      ENNReal.ofReal (Real.pi * ((m₀ : ℝ) - 1 / 8) * (a_n * δ_sl) ^ 2) <
        surfaceVarifoldMass W (ball p_n (a_n * δ_sl)) ∧
      ∀ k : Fin (64 * (m₀ + 1) + 1),
        ENNReal.ofReal (Real.pi * ((m₀ : ℝ) - 1 / 8) *
            (a_n * (1 + (k : ℝ) / ((64 * (m₀ + 1) : ℕ) : ℝ))) ^ 2) <
          surfaceVarifoldMass W (ball p_n (a_n * (1 + (k : ℝ) / ((64 * (m₀ + 1) : ℕ) : ℝ)))) := by
  let _ : ∀ n, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)) :=
    fun n ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) W
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass C_W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass C_W
  have hmass_t : VagueMeasureTendsto
      (fun n ↦ surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)) atTop
      (surfaceVarifoldMass C_W) := ht.surfaceVarifoldMass
  have hscale_lt : ∀ (n : ℕ) {B : Set E} {c : ℝ}, MeasurableSet B →
      surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W) B < ENNReal.ofReal c →
      surfaceVarifoldMass W ((fun z : E ↦ (r n)⁻¹ • (z - q)) ⁻¹' B) <
        ENNReal.ofReal (c * (r n) ^ 2) := by
    intro n B c hB hlt
    rw [surfaceVarifoldMass_parabolicRescale_apply q (hr n) hB] at hlt
    have hr2_pos : 0 < (r n) ^ 2 := sq_pos_of_pos (hr n)
    have hmul := ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hr2_pos).ne'
      ENNReal.ofReal_ne_top hlt
    rw [mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg (r n)⁻¹),
      show (r n)⁻¹ ^ 2 * (r n) ^ 2 = 1 by field_simp [(hr n).ne'],
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul' hr2_pos.le] at hmul
    exact hmul
  have hscale_gt : ∀ (n : ℕ) {B : Set E} {c : ℝ}, MeasurableSet B →
      ENNReal.ofReal c < surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W) B →
      ENNReal.ofReal (c * (r n) ^ 2) <
        surfaceVarifoldMass W ((fun z : E ↦ (r n)⁻¹ • (z - q)) ⁻¹' B) := by
    intro n B c hB hgt
    rw [surfaceVarifoldMass_parabolicRescale_apply q (hr n) hB] at hgt
    have hr2_pos : 0 < (r n) ^ 2 := sq_pos_of_pos (hr n)
    have hmul := ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hr2_pos).ne'
      ENNReal.ofReal_ne_top hgt
    rw [mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg (r n)⁻¹),
      show (r n)⁻¹ ^ 2 * (r n) ^ 2 = 1 by field_simp [(hr n).ne'],
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul' hr2_pos.le] at hmul
    exact hmul
  -- 1. Upper bound on `closedBall x₀ (2 * a₀)`
  have hev_U : ∀ᶠ n in atTop,
      surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W) (closedBall x₀ (2 * a₀)) <
        ENNReal.ofReal (Real.pi * (4 * (m₀ : ℝ) + 1 / 2) * a₀ ^ 2) := by
    let δr : ℝ := a₀ / (16 * ((m₀ : ℝ) + 1))
    have hδr_pos : 0 < δr := by positivity
    have hδr_lt : 2 * a₀ + δr < 4 * a₀ := by
      have : δr ≤ a₀ / 16 := by
        dsimp [δr]; apply div_le_div_of_nonneg_left ha₀.le (by norm_num); nlinarith
      linarith
    have hbound : (m₀ : ℝ) * Real.pi * (2 * a₀ + δr) ^ 2 <
        Real.pi * (4 * (m₀ : ℝ) + 1 / 2) * a₀ ^ 2 := by
      have hden_pos : (0 : ℝ) < 16 * ((m₀ : ℝ) + 1) := by positivity
      have h1 : 1 / (16 * ((m₀ : ℝ) + 1)) ≤ 1 / 16 := by
        apply one_div_le_one_div_of_le (by norm_num); nlinarith
      have h2 : (m₀ : ℝ) / (16 * ((m₀ : ℝ) + 1)) < 1 / 16 := by
        rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 16)]; linarith
      have hexp : (m₀ : ℝ) * (2 + 1 / (16 * ((m₀ : ℝ) + 1))) ^ 2 =
          4 * (m₀ : ℝ) + 4 * ((m₀ : ℝ) / (16 * ((m₀ : ℝ) + 1))) +
            ((m₀ : ℝ) / (16 * ((m₀ : ℝ) + 1))) * (1 / (16 * ((m₀ : ℝ) + 1))) := by
        field_simp; ring
      have h3 : ((m₀ : ℝ) / (16 * ((m₀ : ℝ) + 1))) * (1 / (16 * ((m₀ : ℝ) + 1))) ≤
          (1 / 16) * (1 / 16) := mul_le_mul h2.le h1 (by positivity) (by norm_num)
      have hsq : (m₀ : ℝ) * (2 + 1 / (16 * ((m₀ : ℝ) + 1))) ^ 2 < 4 * (m₀ : ℝ) + 1 / 2 := by
        linarith
      have hmul := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hsq Real.pi_pos) (sq_pos_of_pos ha₀)
      have hlhs : Real.pi * ((m₀ : ℝ) * (2 + 1 / (16 * ((m₀ : ℝ) + 1))) ^ 2) * a₀ ^ 2 =
          (m₀ : ℝ) * Real.pi * (2 * a₀ + δr) ^ 2 := by dsimp [δr]; field_simp
      linarith
    have hlt_C : surfaceVarifoldMass C_W (closedBall x₀ (2 * a₀)) <
        ENNReal.ofReal (Real.pi * (4 * (m₀ : ℝ) + 1 / 2) * a₀ ^ 2) :=
      calc surfaceVarifoldMass C_W (closedBall x₀ (2 * a₀))
          ≤ surfaceVarifoldMass C_W (ball x₀ (2 * a₀ + δr)) :=
            measure_mono (closedBall_subset_ball (by linarith))
        _ = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * (2 * a₀ + δr) ^ 2) :=
            hMass (2 * a₀ + δr) ⟨by positivity, hδr_lt⟩
        _ < ENNReal.ofReal (Real.pi * (4 * (m₀ : ℝ) + 1 / 2) * a₀ ^ 2) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hbound
    exact eventually_measure_compact_lt_of_vague_tendsto hmass_t (isCompact_closedBall x₀ (2 * a₀)) hlt_C
  -- 2. Upper bound on `closedBall x₀ a₀`
  have hev_a : ∀ᶠ n in atTop,
      surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W) (closedBall x₀ a₀) <
        ENNReal.ofReal ((Real.pi * (m₀ : ℝ) + δ_sl) * a₀ ^ 2) := by
    have hη_pos : 0 < δ_sl / (4 * (m₀ : ℝ) * Real.pi + 1) := by positivity [hδ_sl.1]
    let ε_a : ℝ := min (1 / 2 : ℝ) (δ_sl / (4 * (m₀ : ℝ) * Real.pi + 1))
    have hε_pos : 0 < ε_a := lt_min (by norm_num) hη_pos
    have hε_le1 : ε_a ≤ 1 / 2 := min_le_left _ _
    have hε_le2 : ε_a ≤ δ_sl / (4 * (m₀ : ℝ) * Real.pi + 1) := min_le_right _ _
    have hbound : (m₀ : ℝ) * Real.pi * ((1 + ε_a) * a₀) ^ 2 <
        (Real.pi * (m₀ : ℝ) + δ_sl) * a₀ ^ 2 := by
      have hsq : (1 + ε_a) ^ 2 ≤ 1 + 3 * ε_a := by nlinarith
      have hstep : 3 * (m₀ : ℝ) * Real.pi * ε_a < δ_sl := by
        have hden : (0 : ℝ) < 4 * (m₀ : ℝ) * Real.pi + 1 := by positivity
        have hmul := (le_div_iff₀ hden).mp hε_le2
        nlinarith [hδ_sl.1, Real.pi_pos]
      have h1 : (m₀ : ℝ) * Real.pi * (1 + ε_a) ^ 2 < Real.pi * (m₀ : ℝ) + δ_sl := by
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (m₀ : ℝ) * Real.pi)]
      have h2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos ha₀)
      linarith
    have hlt_C : surfaceVarifoldMass C_W (closedBall x₀ a₀) <
        ENNReal.ofReal ((Real.pi * (m₀ : ℝ) + δ_sl) * a₀ ^ 2) :=
      calc surfaceVarifoldMass C_W (closedBall x₀ a₀)
          ≤ surfaceVarifoldMass C_W (ball x₀ ((1 + ε_a) * a₀)) :=
            measure_mono (closedBall_subset_ball (by nlinarith))
        _ = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * ((1 + ε_a) * a₀) ^ 2) :=
            hMass ((1 + ε_a) * a₀) ⟨by positivity, by nlinarith⟩
        _ < ENNReal.ofReal ((Real.pi * (m₀ : ℝ) + δ_sl) * a₀ ^ 2) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity [hδ_sl.1])).mpr hbound
    exact eventually_measure_compact_lt_of_vague_tendsto hmass_t (isCompact_closedBall x₀ a₀) hlt_C
  -- 3. Lower bound on `ball x₀ (a₀ * δ_sl)`
  have hev_sl : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.pi * ((m₀ : ℝ) - 1 / 8) * (a₀ * δ_sl) ^ 2) <
        surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W) (ball x₀ (a₀ * δ_sl)) := by
    have hlt_C : ENNReal.ofReal (Real.pi * ((m₀ : ℝ) - 1 / 8) * (a₀ * δ_sl) ^ 2) <
        surfaceVarifoldMass C_W (ball x₀ (a₀ * δ_sl)) := by
      rw [hMass (a₀ * δ_sl) ⟨mul_pos ha₀ hδ_sl.1, by nlinarith [hδ_sl.2]⟩]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity [hδ_sl.1])).mpr
      nlinarith [Real.pi_pos, sq_pos_of_pos (mul_pos ha₀ hδ_sl.1)]
    exact eventually_measure_open_gt_of_vague_tendsto' hmass_t isOpen_ball hlt_C
  -- 4. Lower bounds on finite net `k : Fin (64 * (m₀ + 1) + 1)`
  have hev_pt : ∀ k : Fin (64 * (m₀ + 1) + 1), ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.pi * ((m₀ : ℝ) - 1 / 8) *
          (a₀ * (1 + (k : ℝ) / ((64 * (m₀ + 1) : ℕ) : ℝ))) ^ 2) <
        surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)
          (ball x₀ (a₀ * (1 + (k : ℝ) / ((64 * (m₀ + 1) : ℕ) : ℝ)))) := by
    intro k
    let pt : ℝ := 1 + (k : ℝ) / ((64 * (m₀ + 1) : ℕ) : ℝ)
    have hpt_pos : 0 < pt := by dsimp [pt]; positivity
    have hpt_le : pt ≤ 2 := by
      dsimp [pt]
      have hk : (k : ℝ) ≤ ((64 * (m₀ + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
      have hdiv : (k : ℝ) / ((64 * (m₀ + 1) : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr hk
      linarith
    have hlt_C : ENNReal.ofReal (Real.pi * ((m₀ : ℝ) - 1 / 8) * (a₀ * pt) ^ 2) <
        surfaceVarifoldMass C_W (ball x₀ (a₀ * pt)) := by
      rw [hMass (a₀ * pt) ⟨mul_pos ha₀ hpt_pos, by nlinarith⟩]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      nlinarith [Real.pi_pos, sq_pos_of_pos (mul_pos ha₀ hpt_pos)]
    exact eventually_measure_open_gt_of_vague_tendsto' hmass_t isOpen_ball hlt_C
  filter_upwards [hev_U, hev_a, hev_sl, eventually_all.mpr hev_pt] with n hU ha hsl hpt
  dsimp only
  refine ⟨?_, ?_, ?_, fun k ↦ ?_⟩
  · have h1 := hscale_lt n isClosed_closedBall.measurableSet hU
    rw [preimage_closedBall_parabolicRescale q x₀ (hr n),
      show r n * (2 * a₀) = 2 * (a₀ * r n) by ring] at h1
    simpa only [show Real.pi * (4 * (m₀ : ℝ) + 1 / 2) * a₀ ^ 2 * (r n) ^ 2 =
      Real.pi * (4 * (m₀ : ℝ) + 1 / 2) * (a₀ * r n) ^ 2 by ring] using h1
  · have h1 := hscale_lt n isClosed_closedBall.measurableSet ha
    rw [preimage_closedBall_parabolicRescale q x₀ (hr n), mul_comm (r n) a₀] at h1
    simpa only [show (Real.pi * (m₀ : ℝ) + δ_sl) * a₀ ^ 2 * (r n) ^ 2 =
      (Real.pi * (m₀ : ℝ) + δ_sl) * (a₀ * r n) ^ 2 by ring] using h1
  · have h1 := hscale_gt n isOpen_ball.measurableSet hsl
    rw [preimage_ball_parabolicRescale q x₀ (hr n),
      show r n * (a₀ * δ_sl) = a₀ * r n * δ_sl by ring] at h1
    simpa only [show Real.pi * ((m₀ : ℝ) - 1 / 8) * (a₀ * δ_sl) ^ 2 * (r n) ^ 2 =
      Real.pi * ((m₀ : ℝ) - 1 / 8) * (a₀ * r n * δ_sl) ^ 2 by ring] using h1
  · have h1 := hscale_gt n isOpen_ball.measurableSet (hpt k)
    rw [preimage_ball_parabolicRescale q x₀ (hr n)] at h1
    convert h1 using 2 <;> ring_nf

/-- **Macroscopic unit-component decomposition along a spatial blowup sequence**:
for any `r n → 0⁺` with `parabolicSurfaceVarifoldRescale q (r n) W → C_W` vaguely,
`C_W` having exact ball mass `m₀ * π * s²` on `ball x₀ s` (`s ∈ (0, 4 * a₀)`,
`‖x₀‖ = 1`, `a₀ ∈ (0, 1 / 16)`), and `Λ` finite on `ball q r₁`, for every
`η_H ∈ (0, 1]` there exists `δ_in ∈ (0, 1 / 2)` such that eventually every
`n` admits an `m₀`-component weak local decomposition `V_n` of `W` on
`ball (q + r n • x₀) (a₀ * r n * δ_in)` with uniform upper ball mass
`≤ π * (1 + η_H) * s²`. -/
public theorem eventually_macro_unit_components_along_seq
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
    (hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    (hMass : ∀ s ∈ Ioo (0 : ℝ) (4 * a₀),
      surfaceVarifoldMass C_W (ball x₀ s) = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2)) :
    ∃ δ_in ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ᶠ n in atTop,
        let p_n := q + r n • x₀
        let R_in := a₀ * r n * δ_in
        ∃ V : Fin m₀ → Measure (SurfaceVarifoldPoint E),
          IsLocalComponentSum W V (ball p_n R_in) ∧
          ∀ l : Fin m₀, ∀ z ∈ closedBall p_n R_in, ∀ s ∈ Ioc (0 : ℝ) R_in,
            (surfaceVarifoldMass (V l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2 := by
  obtain ⟨δ_sl, δ_in, ε_thr, hδ_sl, hδ_in, hε_pos, hε_cut, hε_sl, hε_in, hlo, hhi, hinner⟩ :=
    exists_macro_thresholds m₀ hη_pos
  have hΛ_zero := tendsto_measure_punctured_ball_zero hr₁ hΛ_fin hr hzero
  have hev_Λ := hΛ_zero.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε_pos))
  have hev_m := eventually_macro_mass_bounds_of_vague_tendsto hr ht hm₀ ha₀.1 hδ_sl hMass
  refine ⟨δ_in, hδ_in, ?_⟩
  filter_upwards [hev_Λ, hev_m] with n hΛ_n ⟨hU, ha, hsl, hpt⟩
  let _ (i : ℕ) : IsFiniteMeasureOnCompacts (S i).curvatureEnergyMeasure :=
    (S i).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hΛ_cb : Λ (closedBall (q + r n • x₀) (2 * (a₀ * r n))) < ENNReal.ofReal ε_thr :=
    (measure_mono (closedBall_macro_subset_punctured_ball q x₀ (hr n) hx₀ ha₀)).trans_lt hΛ_n
  have hcurv_ev := eventually_measure_compact_lt_of_vague_tendsto hΛ
    (isCompact_closedBall (q + r n • x₀) (2 * (a₀ * r n))) hΛ_cb
  exact exists_macro_unit_components (mul_pos ha₀.1 (hr n)) hm₀ hη_pos hη_le
    hδ_sl hδ_in hε_cut hε_sl hε_in hlo hhi hinner hSmooth hV hcurv_ev hU ha hsl hpt

private theorem parabolicSurfaceVarifoldRescale_mono
    {V W : Measure (SurfaceVarifoldPoint E)} (q : E) (r : ℝ) (hVW : V ≤ W) :
    parabolicSurfaceVarifoldRescale q r V ≤ parabolicSurfaceVarifoldRescale q r W := by
  let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (r⁻¹ • (p.1 - q), p.2)
  have hg_meas : Measurable g :=
    (((continuous_fst.sub continuous_const).const_smul r⁻¹).prodMk continuous_snd).measurable
  intro B
  rw [parabolicSurfaceVarifoldRescale, parabolicSurfaceVarifoldRescale,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Measure.map_mono hVW hg_meas B) bot_le

/-- **Subsequential vague limit extraction for rescaled macro unit components**:
given a sequence `V n : Fin m₀ → Measure (SurfaceVarifoldPoint E)` of local
component sums of `W` on `ball (q + r n • x₀) (a₀ * r n * δ_in)` with uniform
upper ball mass `≤ π * (1 + η_H) * s²`, and `parabolicSurfaceVarifoldRescale q (r n) W → C_W`
vaguely, extract a strict subsequence `φ` and regular vague limit measures
`C : Fin m₀ → Measure (SurfaceVarifoldPoint E)` preserving the uniform upper
ball mass bound on every open ball `ball z s` (`z ∈ closedBall x₀ (a₀ * δ_in)`,
`s ∈ (0, a₀ * δ_in)`). -/
public theorem rescaled_macro_components_subseq_limit
    {W C_W : Measure (SurfaceVarifoldPoint E)} [W.Regular] [C_W.Regular]
    {q x₀ : E} {a₀ δ_in η_H : ℝ} {r : ℕ → ℝ} {m₀ : ℕ}
    {V : ℕ → Fin m₀ → Measure (SurfaceVarifoldPoint E)}
    (hr : ∀ n, 0 < r n) (_ha₀ : 0 < a₀) (_hδ_in : 0 < δ_in) (hη_pos : 0 < η_H)
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    (hsum : ∀ n, IsLocalComponentSum W (V n) (ball (q + r n • x₀) (a₀ * r n * δ_in)))
    (hub : ∀ n (l : Fin m₀), ∀ z ∈ closedBall (q + r n • x₀) (a₀ * r n * δ_in),
      ∀ s ∈ Ioc (0 : ℝ) (a₀ * r n * δ_in),
        (surfaceVarifoldMass (V n l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2) :
    ∃ (C : Fin m₀ → Measure (SurfaceVarifoldPoint E)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ l, (C l).Regular) ∧
      (∀ l, VagueMeasureTendsto
        (fun n ↦ parabolicSurfaceVarifoldRescale q (r (φ n)) (V (φ n) l)) atTop (C l)) ∧
      (∀ l, ∀ z ∈ closedBall x₀ (a₀ * δ_in), ∀ s ∈ Ioo (0 : ℝ) (a₀ * δ_in),
        surfaceVarifoldMass (C l) (ball z s) ≤ ENNReal.ofReal (Real.pi * (1 + η_H) * s ^ 2)) := by
  let μ : ℕ → Fin m₀ → Measure (SurfaceVarifoldPoint E) :=
    fun n l ↦ parabolicSurfaceVarifoldRescale q (r n) (V n l)
  have hcomp : ∀ (l : Fin m₀) (K : Set (SurfaceVarifoldPoint E)), IsCompact K →
      ∃ M : ℝ≥0, ∀ n, μ n l K ≤ M := by
    intro l K hK
    let _ : ∀ n, IsFiniteMeasureOnCompacts
        (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)) :=
      fun n ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) W
        isFiniteMeasureOnCompacts_surfaceVarifoldMass _
    obtain ⟨M, hM⟩ := ht.surfaceVarifoldMass.exists_uniform_compact_mass
      (hK.image continuous_fst) 0
    refine ⟨M, fun n ↦ ?_⟩
    have hle := parabolicSurfaceVarifoldRescale_mono q (r n) ((hsum n).le l) K
    have hsub : K ⊆ Prod.fst ⁻¹' (Prod.fst '' K) := fun _ hp ↦ mem_image_of_mem _ hp
    have hWle : parabolicSurfaceVarifoldRescale q (r n) W K ≤
        surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W) (Prod.fst '' K) := by
      rw [surfaceVarifoldMass, Measure.map_apply measurable_fst
        (hK.image continuous_fst).measurableSet]
      exact measure_mono hsub
    exact hle.trans (hWle.trans (hM n))
  obtain ⟨C, φ, hφ, hCr, hConv⟩ := exists_vague_subseq_of_uniform_compact_mass_countable μ hcomp
  refine ⟨C, φ, hφ, hCr, hConv, fun l z hz s hs ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  let _ : ∀ n, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (μ (φ n) l)) := by
    intro n
    let _ : (V (φ n) l).Regular := (hsum (φ n)).1 l
    let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr (φ n)) (V (φ n) l)
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let _ : (C l).Regular := hCr l
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (C l)) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hev := eventually_measure_open_gt_of_vague_tendsto' (hConv l).surfaceVarifoldMass
    isOpen_ball hgt
  obtain ⟨n, hn⟩ := hev.exists
  have hrn : 0 < r (φ n) := hr (φ n)
  have hzr : q + r (φ n) • z ∈ closedBall (q + r (φ n) • x₀) (a₀ * r (φ n) * δ_in) := by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have hsub : q + r (φ n) • z - (q + r (φ n) • x₀) = r (φ n) • (z - x₀) := by
      rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hrn.le]
    calc r (φ n) * ‖z - x₀‖ ≤ r (φ n) * (a₀ * δ_in) := mul_le_mul_of_nonneg_left hz hrn.le
      _ = a₀ * r (φ n) * δ_in := by ring
  have hsr : r (φ n) * s ∈ Ioc (0 : ℝ) (a₀ * r (φ n) * δ_in) :=
    ⟨mul_pos hrn hs.1, by nlinarith [hs.2]⟩
  have hreal_le := hub (φ n) l (q + r (φ n) • z) hzr (r (φ n) * s) hsr
  have hr2_pos : 0 < (r (φ n)) ^ 2 := sq_pos_of_pos hrn
  have hmul : ENNReal.ofReal ((r (φ n)) ^ 2) * ENNReal.ofReal (Real.pi * (1 + η_H) * s ^ 2) <
      ENNReal.ofReal ((r (φ n)) ^ 2) * surfaceVarifoldMass (μ (φ n) l) (ball z s) :=
    ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hr2_pos).ne' ENNReal.ofReal_ne_top hn
  rw [show μ (φ n) l = parabolicSurfaceVarifoldRescale q (r (φ n)) (V (φ n) l) from rfl,
    surfaceVarifoldMass_parabolicRescale_apply q hrn isOpen_ball.measurableSet,
    preimage_ball_parabolicRescale q z hrn,
    ← mul_assoc, ← ENNReal.ofReal_mul hr2_pos.le,
    ← ENNReal.ofReal_mul hr2_pos.le,
    show (r (φ n)) ^ 2 * (r (φ n))⁻¹ ^ 2 = 1 by field_simp [hrn.ne'],
    ENNReal.ofReal_one, one_mul] at hmul
  have hfin : surfaceVarifoldMass (V (φ n) l) (ball (q + r (φ n) • z) (r (φ n) * s)) ≠ ⊤ := by
    let _ : (V (φ n) l).Regular := (hsum (φ n)).1 l
    let _ := isFiniteMeasureOnCompacts_surfaceVarifoldMass (V (φ n) l)
    exact ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (measure_mono ball_subset_closedBall)
  have hlt_real : Real.pi * (1 + η_H) * (r (φ n) * s) ^ 2 <
      (surfaceVarifoldMass (V (φ n) l)).real (ball (q + r (φ n) • z) (r (φ n) * s)) := by
    have h1 : ENNReal.ofReal (Real.pi * (1 + η_H) * (r (φ n) * s) ^ 2) <
        surfaceVarifoldMass (V (φ n) l) (ball (q + r (φ n) • z) (r (φ n) * s)) := by
      simpa only [show (r (φ n)) ^ 2 * (Real.pi * (1 + η_H) * s ^ 2) =
        Real.pi * (1 + η_H) * (r (φ n) * s) ^ 2 by ring] using hmul
    rw [Measure.real]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin).mp h1
  linarith

end MacroAlongBlowupSequence

end LeanGeometry.Ilmanen1995
