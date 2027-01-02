module

public import LeanGeometry.Ilmanen1995.LocalUnitSheets
import LeanGeometry.Ilmanen1995.EmbeddedEndMacroUnitDensity
public import LeanGeometry.Ilmanen1995.MaterialSheetLimits
import all LeanGeometry.Ilmanen1995.MacroSheetExtraction
import all LeanGeometry.Ilmanen1995.BlowupAtlasMacroComponents
import all LeanGeometry.Ilmanen1995.ComponentAreaBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact unit sheets on a fixed fraction of an almost integral mass window

Use the regular cut and joint component limits from macroscopic extraction.
A single choice of slack works for every integer up to the prescribed bound.
It controls the energy, the error in the mass ratio and the inner radius.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {a s r η η' : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ}

omit [BorelSpace E] in
/-- Restriction preserves all sheets as marked measures, allowing a sheet to
miss the smaller ball. -/
public theorem HasLocalUnitSheets.mono (h : HasLocalUnitSheets W θ p s η V)
    (hr : 0 < r) (hrs : r ≤ s) (hη : η ≤ η') :
    HasLocalUnitSheets W θ p r η' V := by
  obtain ⟨_, ⟨hreg, R, hR, he, hzero⟩, hc, hn⟩ := h
  have hsub := ball_subset_ball (x := p) hrs
  refine ⟨hr, ⟨hreg, R, hR, he, measure_mono_null (preimage_mono hsub) hzero⟩, ?_,
    fun z hz ↦ hn z (hsub hz)⟩
  intro j
  obtain ⟨hm, hw, hd⟩ := hc j
  refine ⟨?_, ⟨hw.1, fun Y hY hc ht ↦ hw.2 Y hY hc (ht.trans hsub)⟩,
    fun z hz ↦ hd z (hsub hz)⟩
  intro z hz t ht
  exact (hm z (hsub hz) t ⟨ht.1, ht.2.trans hrs⟩).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right hη _) Real.pi_nonneg) (sq_nonneg _))

private theorem sheets_of_macro (hs : 0 < s) (hθ : HasIntegralPlaneTangents W θ)
    (hsum : IsLocalComponentSum W V (ball p s))
    (hweak : ∀ j, IsWeakStaticSurfaceShrinkerOn (V j) (ball p s))
    (hη : 0 < η) (hsmall : (m : ℝ) * η < 1)
    (hu : ∀ j, ∀ z ∈ closedBall p s, ∀ r ∈ Ioc (0 : ℝ) s,
      (surfaceVarifoldMass (V j)).real (ball z r) ≤ Real.pi * (1 + η) * r ^ 2)
    (hl : ∀ j, ∀ z ∈ (surfaceVarifoldMass (V j)).support, z ∈ ball p s →
      ∃ d : ℝ, Real.pi ≤ d ∧
        Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass (V j)).real (ball z r) / r ^ 2)
          (𝓝[>] 0) (𝓝 d)) :
    HasLocalUnitSheets W θ p s η V := by
  have hcount (z) (hz : z ∈ ball p s) (hz' : z ∈ (surfaceVarifoldMass W).support) :
      (∃ j, z ∈ (surfaceVarifoldMass (V j)).support) ∧
      θ z = (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ) ∧
      ∀ j, z ∈ (surfaceVarifoldMass (V j)).support →
        Tendsto (fun r ↦ (surfaceVarifoldMass (V j)).real (ball z r) / (Real.pi * r ^ 2))
          (𝓝[>] 0) (𝓝 1) := by
    obtain ⟨⟨n, hn, he⟩, ht, _⟩ := hθ z hz'
    rw [he] at ht
    obtain ⟨hnum, hd⟩ := unit_density_of_macro_components_weak hsum hz hη hsmall ht hu hl
    obtain ⟨j, hj⟩ := (Nat.card_pos_iff.mp (hnum ▸ hn)).1.some
    exact ⟨⟨j, hj⟩, he.trans (congrArg Nat.cast hnum), hd⟩
  exact ⟨hs, hsum, fun j ↦ ⟨fun z hz ↦ hu j z (ball_subset_closedBall hz), hweak j,
    fun z hz hj ↦ (hcount z hz (hsum.support_subset j hj)).2.2 j hj⟩,
    fun z hz ↦ ⟨⟨fun hz' ↦ (hcount z hz hz').1, fun ⟨j, hj⟩ ↦ hsum.support_subset j hj⟩,
      fun hz' ↦ (hcount z hz hz').2.1⟩⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {X : ℕ → ProperImmersedSurfaceSlice M E}

set_option maxHeartbeats 900000 in
/-- Uniform macroscopic extraction on an interval of radii with almost
integral mass ratio. No condition on the multiplicity at the center is needed. -/
public theorem exists_macro_sheet_threshold (N : ℕ) (hη : 0 < η) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {m : ℕ} {p : E} {a : ℝ}
        {W : Measure (SurfaceVarifoldPoint E)} [W.Regular] {θ : E → ℝ}
        {X : ℕ → ProperImmersedSurfaceSlice M E},
      0 < m → m ≤ N → 0 < a →
      HasIntegralPlaneTangents W θ →
      (∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (X i).position) →
      VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W →
      (∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0)) →
      (∀ᶠ i in atTop, (X i).curvatureEnergyMeasure (closedBall p (2*a)) < ENNReal.ofReal σ) →
      (∀ r ∈ Icc (σ*a) (2*a),
        Real.pi * ((m : ℝ) - σ) * r^2 < (surfaceVarifoldMass W).real (ball p r) ∧
        (surfaceVarifoldMass W).real (closedBall p r) < Real.pi * ((m : ℝ) + σ) * r^2) →
      ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
        HasLocalUnitSheets W θ p (σ*a) η V ∧ HasMaterialSheetLimits X p (σ*a) V := by
  let u := min η (1 / ((N : ℝ) + 1))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := (min_le_right ..).trans (one_div_le_one_div_of_le zero_lt_one
    (le_add_of_nonneg_left (Nat.cast_nonneg N)) |>.trans (by norm_num))
  choose sl d e hsl hd he hc h₁ h₂ hlo hhi hi using fun n ↦ exists_macro_thresholds n hu
  let b (n : ℕ) := min (1/8) (min (sl n) (min (sl n / Real.pi) (min (d n) (e n))))
  have hb (n) : 0 < b n := by
    have := (hsl n).1
    have := (hd n).1
    have := he n
    unfold b
    positivity
  obtain ⟨n, _, hmin⟩ := Finset.exists_min_image (Finset.range (N+1)) b
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let σ := b n
  have hs : 0 < σ := hb n
  have hs8 : σ ≤ 1/8 := min_le_left ..
  refine ⟨σ, ⟨hs, by linarith⟩, ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ m p a W hW θ X hm hN ha hθ hsm hv hdef hcurv hmass
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hσ := (le_min_iff.mp (hmin m (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))).2
  obtain ⟨hsl', hσ⟩ := le_min_iff.mp hσ
  obtain ⟨hπ, hσ⟩ := le_min_iff.mp hσ
  obtain ⟨hd', he'⟩ := le_min_iff.mp hσ
  have hmul : (m : ℝ) * u < 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right η _) (Nat.cast_nonneg m)).trans_lt ?_
    rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
    exact (Nat.cast_le.mpr hN).trans_lt (lt_add_one _)
  have hsa : σ * a ≤ a := mul_le_of_le_one_left ha.le (by linarith)
  have hlow (r : ℝ) (hr : r ∈ Icc (σ*a) (2*a)) :
      ENNReal.ofReal (Real.pi * ((m : ℝ) - 1/8) * r^2) < surfaceVarifoldMass W (ball p r) := by
    have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hs8 (m : ℝ)) Real.pi_nonneg) (sq_nonneg r)).trans_lt (hmass r hr).1
    have hpos : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos' : 0 ≤ (m : ℝ) - 1/8 := by linarith
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) measure_ball_lt_top.ne).mpr hh
  have hbig : surfaceVarifoldMass W (closedBall p (2*a)) <
      ENNReal.ofReal (Real.pi * (4*(m : ℝ) + 1/2) * a^2) := by
    rw [← ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    apply (hmass _ ⟨by linarith, le_rfl⟩).2.trans_le
    calc
      _ = Real.pi * (4 * (m : ℝ) + 4*σ) * a^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith) Real.pi_nonneg) (sq_nonneg _)
  have hmid : surfaceVarifoldMass W (closedBall p a) <
      ENNReal.ofReal ((Real.pi*(m : ℝ) + sl m)*a^2) := by
    rw [← ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne]
    apply (ENNReal.ofReal_lt_ofReal_iff (by have := (hsl m).1; positivity)).mpr
    exact (hmass a ⟨hsa, by linarith⟩).2.trans_le (mul_le_mul_of_nonneg_right
      (by linarith only [(le_div_iff₀ Real.pi_pos).mp hπ]) (sq_nonneg _))
  have hl := hlow (a * sl m) ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsl' ha.le,
    (mul_le_of_le_one_right ha.le (hsl m).2.le).trans (by linarith)⟩
  have hgrid (k : Fin (64 * (m + 1) + 1)) :
      a * (1 + (k : ℝ) / ((64 * (m + 1) : ℕ) : ℝ)) ∈ Icc (σ*a) (2*a) := by
    have hk : (k : ℝ) ≤ ((64 * (m + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hk' := (div_le_one (by positivity)).mpr hk
    constructor
    · exact hsa.trans (le_mul_of_one_le_right ha.le (le_add_of_nonneg_right (by positivity)))
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [hk']) ha.le
  obtain ⟨V, hlim, hsum, hweak, hup, hdens⟩ := exists_macro_unit_components_with_limits ha hm hu hu1
    (hsl m) (hd m) (hc m) (h₁ m) (h₂ m) (hlo m) (hhi m) (hi m) hsm hv hdef
    (hcurv.mono fun _ hx ↦ hx.trans_le (ENNReal.ofReal_le_ofReal he')) hbig hmid hl
    (fun k ↦ hlow _ (hgrid k)) (fun z hz _ ↦ ⟨_, (hθ z hz).2.1⟩)
  have hv' := sheets_of_macro (mul_pos ha (hd m).1) hθ hsum hweak hu hmul hup hdens
  have hrad : σ*a ≤ a * d m := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hd' ha.le
  exact ⟨V, hv'.mono (mul_pos hs ha) hrad (min_le_left ..), hlim.mono hrad⟩

end LeanGeometry.Ilmanen1995
