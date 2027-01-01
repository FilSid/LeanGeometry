module

public import LeanGeometry.Ilmanen1995.BlowupAtlasPeriodicTraces
public import LeanGeometry.Ilmanen1995.EmbeddedEndPlaneSumFlatness
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Theorem 1 Branched Self-Shrinker Closure (Final Step)
(Ilmanen 1995, Theorem 1, Step 4)

This module completes the 3 final theorems to eliminate `{ι, φ, c, r_end}` completely from
`BlowupAtlasRadialLogFlow.theorem1_punctureFilling_with_beltrami_isothermal` in arbitrary finite
ambient dimension `E`:

1. **`exists_radialSq_regular_radius_at_concentration_point`**: near every `q ∈ Q`, there is
   `r_reg ∈ (0, r_iso)` with nonvanishing `mfderiv (atlasRadialSq D.atlas q)` on
   `D.atlas.immersion ⁻¹' (ball q (2 * r_reg) \ {q})`.
2. **`exists_smooth_periodic_immersions_of_compact_1d`**: upgrades
   `exists_periodic_traces_of_compact_smooth_1d` to `C^∞`, `(2 * Real.pi)`-periodic immersions
   injective on `Ioc 0 (2 * Real.pi)`.
3. **`unconditional_theorem1_punctureFilling_branched_shrinker`**: applies
   `BlowupAtlasRadialLogFlow.theorem1_punctureFilling_with_beltrami_isothermal` with zero external
   `{ι, φ, c, r_end}` parameters.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section SmoothPeriodic1D

/-- Any continuous injective map `f : ℝ → ℝ` on an open interval `Ioo a b` is either strictly
increasing or strictly decreasing. -/
private theorem strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Ioo
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b)) (hinj : InjOn f (Ioo a b)) :
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  have hmono_Icc : ∀ c d, a < c → c < d → d < b →
      StrictMonoOn f (Icc c d) ∨ StrictAntiOn f (Icc c d) := by
    intro c d hac hcd hdb
    have hsub : Icc c d ⊆ Ioo a b := fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
    have hc := hcont.mono hsub
    have hi := hinj.mono hsub
    rcases lt_or_gt_of_ne (fun heq ↦ hcd.ne (hi (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) heq))
      with hlt | hgt
    · left
      intro x hx y hy hxy
      by_contra hle; push Not at hle
      have hne : f x ≠ f y := fun h ↦ hxy.ne (hi hx hy h)
      have hgt' : f y < f x := lt_of_le_of_ne hle hne.symm
      by_cases hfx : f x < f c
      · have hcd_mem : f c ∈ Icc (f y) (f d) := ⟨(hgt'.trans hfx).le, hlt.le⟩
        obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hy.2 (hc.mono (Icc_subset_Icc hy.1 le_rfl)) hcd_mem
        have : z = c := hi ⟨hy.1.trans hz.1, hz.2⟩ (left_mem_Icc.mpr hcd.le) hfz
        linarith [hz.1, hx.1]
      · push Not at hfx
        by_cases hyc : f y ≤ f c
        · have : f c ∈ Icc (f y) (f x) := ⟨hyc, hfx⟩
          obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hxy.le (hc.mono (Icc_subset_Icc hx.1 hy.2)) this
          have : z = c := hi ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ (left_mem_Icc.mpr hcd.le) hfz
          have hxc : x = c := le_antisymm (this ▸ hz.1) hx.1
          have hmem : f c ∈ Icc (f y) (f d) := ⟨(hgt'.trans_eq (congrArg f hxc)).le, hlt.le⟩
          obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hy.2 (hc.mono (Icc_subset_Icc hy.1 le_rfl)) hmem
          have : w = c := hi ⟨hy.1.trans hw.1, hw.2⟩ (left_mem_Icc.mpr hcd.le) hfw
          linarith [hw.1, hx.1]
        · push Not at hyc
          have : f y ∈ Icc (f c) (f x) := ⟨hyc.le, hgt'.le⟩
          obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hx.1 (hc.mono (Icc_subset_Icc le_rfl hx.2)) this
          have : z = y := hi ⟨hz.1, hz.2.trans hx.2⟩ hy hfz
          linarith [hz.2]
    · right
      have hanti : StrictMonoOn (fun x ↦ -f x) (Icc c d) := by
        intro x hx y hy hxy
        by_contra hle; push Not at hle
        have hneg_lt : -f c < -f d := neg_lt_neg hgt
        have hne : -f x ≠ -f y := fun h ↦ hxy.ne (hi hx hy (neg_injective h))
        have hgt' : -f y < -f x := lt_of_le_of_ne hle hne.symm
        have hc' : ContinuousOn (fun x ↦ -f x) (Icc c d) := hc.neg
        have hi' : InjOn (fun x ↦ -f x) (Icc c d) := fun u hu v hv huv ↦ hi hu hv (neg_injective huv)
        by_cases hfx : -f x < -f c
        · have hcd_mem : -f c ∈ Icc (-f y) (-f d) := ⟨(hgt'.trans hfx).le, hneg_lt.le⟩
          obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hy.2 (hc'.mono (Icc_subset_Icc hy.1 le_rfl)) hcd_mem
          have : z = c := hi' ⟨hy.1.trans hz.1, hz.2⟩ (left_mem_Icc.mpr hcd.le) hfz
          linarith [hz.1, hx.1]
        · push Not at hfx
          by_cases hyc : -f y ≤ -f c
          · have : -f c ∈ Icc (-f y) (-f x) := ⟨hyc, hfx⟩
            obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hxy.le (hc'.mono (Icc_subset_Icc hx.1 hy.2)) this
            have : z = c := hi' ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ (left_mem_Icc.mpr hcd.le) hfz
            have hxc : x = c := le_antisymm (this ▸ hz.1) hx.1
            have hmem : -f c ∈ Icc (-f y) (-f d) :=
              ⟨(hgt'.trans_eq (congrArg (fun u ↦ -f u) hxc)).le, hneg_lt.le⟩
            obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hy.2 (hc'.mono (Icc_subset_Icc hy.1 le_rfl)) hmem
            have : w = c := hi' ⟨hy.1.trans hw.1, hw.2⟩ (left_mem_Icc.mpr hcd.le) hfw
            linarith [hw.1, hx.1]
          · push Not at hyc
            have : -f y ∈ Icc (-f c) (-f x) := ⟨hyc.le, hgt'.le⟩
            obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hx.1 (hc'.mono (Icc_subset_Icc le_rfl hx.2)) this
            have : z = y := hi' ⟨hz.1, hz.2.trans hx.2⟩ hy hfz
            linarith [hz.2]
      exact fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (hanti hx hy hxy)
  let m₁ : ℝ := a + (b - a) / 3
  let m₂ : ℝ := a + 2 * (b - a) / 3
  have hm₁ : m₁ ∈ Ioo a b := ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩
  have hm₂ : m₂ ∈ Ioo a b := ⟨by dsimp [m₂]; linarith, by dsimp [m₂]; linarith⟩
  have hm12 : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hne_m : f m₁ ≠ f m₂ := fun h ↦ hm12.ne (hinj hm₁ hm₂ h)
  rcases lt_or_gt_of_ne hne_m with hlt | hgt
  · left
    intro x hx y hy hxy
    let c := min x m₁
    let d := max y m₂
    have hac : a < c := lt_min hx.1 hm₁.1
    have hdb : d < b := max_lt hy.2 hm₂.2
    have hcd : c < d := (min_le_right x m₁).trans_lt (hm12.trans_le (le_max_right y m₂))
    have hxc : x ∈ Icc c d := ⟨min_le_left x m₁, hxy.le.trans (le_max_left y m₂)⟩
    have hyd : y ∈ Icc c d := ⟨(min_le_left x m₁).trans hxy.le, le_max_left y m₂⟩
    have hm1c : m₁ ∈ Icc c d := ⟨min_le_right x m₁, hm12.le.trans (le_max_right y m₂)⟩
    have hm2c : m₂ ∈ Icc c d := ⟨(min_le_right x m₁).trans hm12.le, le_max_right y m₂⟩
    rcases hmono_Icc c d hac hcd hdb with hm | ha
    · exact hm hxc hyd hxy
    · linarith [ha hm1c hm2c hm12]
  · right
    intro x hx y hy hxy
    let c := min x m₁
    let d := max y m₂
    have hac : a < c := lt_min hx.1 hm₁.1
    have hdb : d < b := max_lt hy.2 hm₂.2
    have hcd : c < d := (min_le_right x m₁).trans_lt (hm12.trans_le (le_max_right y m₂))
    have hxc : x ∈ Icc c d := ⟨min_le_left x m₁, hxy.le.trans (le_max_left y m₂)⟩
    have hyd : y ∈ Icc c d := ⟨(min_le_left x m₁).trans hxy.le, le_max_left y m₂⟩
    have hm1c : m₁ ∈ Icc c d := ⟨min_le_right x m₁, hm12.le.trans (le_max_right y m₂)⟩
    have hm2c : m₂ ∈ Icc c d := ⟨(min_le_right x m₁).trans hm12.le, le_max_right y m₂⟩
    rcases hmono_Icc c d hac hcd hdb with hm | ha
    · linarith [hm hm1c hm2c hm12]
    · exact ha hxc hyd hxy

/-- Local real lift of `q : ℝ → AddCircle T` around any point `t₀ : ℝ`. -/
private theorem isOpenEmbedding_coe_addCircle_Ioo {T : ℝ} (hT : 0 < T) (t₀ : ℝ) :
    IsOpenEmbedding (fun t : Ioo (t₀ - T / 4) (t₀ + T / 4) ↦ (t.val : AddCircle T)) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hcont : Continuous (fun t : Ioo (t₀ - T / 4) (t₀ + T / 4) ↦ (t.val : AddCircle T)) :=
    continuous_quotient_mk'.comp continuous_subtype_val
  have hinj : Injective (fun t : Ioo (t₀ - T / 4) (t₀ + T / 4) ↦ (t.val : AddCircle T)) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    have hsub : u - v ∈ AddSubgroup.zmultiples T :=
      (QuotientAddGroup.eq_iff_sub_mem (N := AddSubgroup.zmultiples T)).mp huv
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
    have hbound : |u - v| < T / 2 := by
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    have hkz : k = 0 := by
      rw [zsmul_eq_mul] at hk
      have habs : |(k : ℝ)| * T < T / 2 := by
        simpa [← hk, abs_mul, abs_of_pos hT] using hbound
      have hk_lt : |(k : ℝ)| < 1 / 2 := by nlinarith
      have h1 : (|k| : ℝ) < 1 := by exact_mod_cast (by linarith : |(k : ℝ)| < 1)
      have h2 : |k| < 1 := by exact_mod_cast h1
      exact abs_lt.mp h2 |> fun ⟨a, b⟩ ↦ by omega
    rw [hkz, zero_zsmul] at hk
    exact Subtype.ext (sub_eq_zero.mp hk.symm)
  have hopen : IsOpenMap (fun t : Ioo (t₀ - T / 4) (t₀ + T / 4) ↦ (t.val : AddCircle T)) := by
    intro s hs
    have hs' : IsOpen (Subtype.val '' s : Set ℝ) :=
      isOpen_Ioo.isOpenMap_subtype_val s hs
    have := QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples T) (U := Subtype.val '' s) hs'
    simpa [image_image] using this
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

/-- Any continuous map `g : ℝ → AddCircle T` lifts continuously to `ℝ` on `[0, R]`. -/
private theorem exists_lift_addCircle_Icc {T : ℝ} (hT : 0 < T) {R : ℝ} (hR : 0 ≤ R)
    {g : ℝ → AddCircle T} (hg : Continuous g) {b₀ : ℝ} (hb₀ : (b₀ : AddCircle T) = g 0) :
    ∃ β : ℝ → ℝ, ContinuousOn β (Icc 0 R) ∧ β 0 = b₀ ∧
      ∀ t ∈ Icc 0 R, (β t : AddCircle T) = g t := by
  classical
  have : Fact (0 < T) := ⟨hT⟩
  have hOE0 := isOpenEmbedding_coe_addCircle_Ioo hT 0
  let W0 : Set (AddCircle T) :=
    range (fun t : Ioo ((0 : ℝ) - T / 4) ((0 : ℝ) + T / 4) ↦ (t.val : AddCircle T))
  have hW0_open : IsOpen W0 := hOE0.isOpen_range
  have h0_W0 : (0 : AddCircle T) ∈ W0 := ⟨⟨0, by linarith, by linarith⟩, rfl⟩
  let d : ℝ × ℝ → AddCircle T := fun q ↦ g q.2 - g q.1
  have hd_cont : Continuous d := (hg.comp continuous_snd).sub (hg.comp continuous_fst)
  have hstep : ∃ δ > 0, ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, |t - s| < δ → g t - g s ∈ W0 := by
    have hopen_pre : IsOpen (d ⁻¹' W0) := hW0_open.preimage hd_cont
    have heach : ∀ s ∈ Icc 0 R, ∃ r > 0, ∀ t₁ t₂, |t₁ - s| < r → |t₂ - s| < r →
        g t₂ - g t₁ ∈ W0 := fun s _ ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_pre (s, s) (by simp [d, h0_W0])
      exact ⟨r, hr, fun t₁ t₂ h1 h2 ↦ hball (a := (t₁, t₂)) (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using h1, by simpa [Real.dist_eq] using h2⟩)⟩
    choose r hr_pos hr_sub using heach
    obtain ⟨F, hF_cov⟩ := (isCompact_Icc (a := 0) (b := R)).elim_finite_subcover
      (fun s : Icc 0 R ↦ Metric.ball s.val (r s.val s.property / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (by linarith [hr_pos t ht])⟩)
    by_cases hF_ne : F.Nonempty
    · let δ : ℝ := F.inf' hF_ne fun s ↦ r s.val s.property / 2
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ by linarith [hr_pos s.val s.property]
      refine ⟨δ, hδ_pos, fun s hs t ht hts ↦ ?_⟩
      obtain ⟨u, huF, hus⟩ := mem_iUnion₂.mp (hF_cov hs)
      have hδ_le : δ ≤ r u.val u.property / 2 := Finset.inf'_le _ huF
      have hus' : |s - u.val| < r u.val u.property / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hus
      have h2 : |t - u.val| < r u.val u.property := by
        calc |t - u.val| = |(t - s) + (s - u.val)| := by congr 1; ring
          _ ≤ |t - s| + |s - u.val| := abs_add_le _ _
          _ < δ + r u.val u.property / 2 := add_lt_add hts hus'
          _ ≤ r u.val u.property := by linarith
      exact hr_sub u.val u.property s t (by linarith) h2
    · refine ⟨1, one_pos, fun s hs _ _ _ ↦ ?_⟩
      have := hF_cov hs; simp [Finset.not_nonempty_iff_eq_empty.mp hF_ne] at this
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hstep
  obtain ⟨n, hn⟩ := exists_nat_gt (R / δ)
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let step : ℝ := R / N
  have hstep_nn : 0 ≤ step := div_nonneg hR hN_pos.le
  have hstep_lt : step < δ := by
    have hR_lt : R < δ * (N : ℝ) := by
      have h1 : R < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
      have h2 : (n : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
      nlinarith
    exact (div_lt_iff₀ hN_pos).mpr hR_lt
  let l0 : AddCircle T → ℝ := fun z ↦
    if hz : z ∈ W0 then (hOE0.toHomeomorph.symm ⟨z, hz⟩).val else 0
  have hl0_spec : ∀ z (hz : z ∈ W0), (l0 z : AddCircle T) = z := fun z hz ↦ by
    simp only [l0, dite_eq_left hz]
    exact congrArg Subtype.val (hOE0.toHomeomorph.apply_symm_apply ⟨z, hz⟩)
  have hl0_zero : l0 0 = 0 := by
    have hEq : hOE0.toHomeomorph.symm ⟨0, h0_W0⟩ = ⟨0, by linarith, by linarith⟩ :=
      hOE0.injective (congrArg Subtype.val (hOE0.toHomeomorph.apply_symm_apply ⟨0, h0_W0⟩))
    simp [l0, dite_eq_left h0_W0, hEq]
  have hl0_cont : ContinuousOn l0 W0 := by
    intro z hz
    have h1 : ContinuousAt (fun w : W0 ↦ (hOE0.toHomeomorph.symm w).val) ⟨z, hz⟩ :=
      continuous_subtype_val.continuousAt.comp hOE0.toHomeomorph.symm.continuous.continuousAt
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp h1 ε hε
    refine ⟨r, hr, fun w hwW hwr ↦ ?_⟩
    simp only [l0, dite_eq_left hwW, dite_eq_left hz]
    exact hball hwr
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ β : ℝ → ℝ, ContinuousOn β (Icc 0 (k * step)) ∧ β 0 = b₀ ∧
        ∀ t ∈ Icc 0 (k * step), (β t : AddCircle T) = g t := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ ↦ b₀, continuousOn_const, rfl, fun t ht ↦ by
        have : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        simpa [this] using hb₀⟩
    | succ m ih =>
      obtain ⟨βm, hβm_cont, hβm_0, hβm_eq⟩ := ih (Nat.le_of_succ_le hk)
      let a : ℝ := m * step
      let b : ℝ := (m + 1) * step
      let βr : ℝ → ℝ := fun t ↦ βm a + l0 (g t - g a)
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg m) hstep_nn
      have ha_mem : a ∈ Icc 0 R := ⟨ha_nn, by
        have : (m : ℝ) ≤ N := by exact_mod_cast Nat.le_of_succ_le hk
        calc (m : ℝ) * step ≤ N * step := mul_le_mul_of_nonneg_right this hstep_nn
          _ = R := mul_div_cancel₀ R hN_pos.ne'⟩
      have hba : b - a = step := by dsimp [a, b]; ring
      have hmap : MapsTo (fun t ↦ g t - g a) (Icc a b) W0 := fun t ht ↦ by
        have htR : t ∈ Icc 0 R := ⟨ha_nn.trans ht.1, by
          have : (m + 1 : ℝ) ≤ N := by exact_mod_cast hk
          calc t ≤ (m + 1) * step := ht.2
            _ ≤ N * step := mul_le_mul_of_nonneg_right this hstep_nn
            _ = R := mul_div_cancel₀ R hN_pos.ne'⟩
        have habs : |t - a| < δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hba, hstep_lt]
        exact hδ_sub a ha_mem t htR habs
      have hβr_cont : ContinuousOn βr (Icc a b) :=
        continuousOn_const.add (hl0_cont.comp (hg.continuousOn.sub continuousOn_const) hmap)
      let β : ℝ → ℝ := fun t ↦ if t ≤ a then βm t else βr t
      refine ⟨β, ?_, ?_, ?_⟩
      · have h1 : ContinuousOn β (Icc 0 a) := hβm_cont.congr fun t ht ↦ by
          dsimp [β]; rw [ite_eq_left ht.2]
        have h2 : ContinuousOn β (Icc a b) := hβr_cont.congr fun t ht ↦ by
          dsimp [β]
          by_cases hta : t ≤ a
          · have : t = a := le_antisymm hta ht.1
            rw [ite_eq_left hta, this]; simp [βr, hl0_zero]
          · rw [ite_eq_right hta]
        have hunion : Icc 0 ((m + 1 : ℕ) * step) = Icc 0 a ∪ Icc a b := by
          ext t; simp only [mem_Icc, mem_union, Nat.cast_add, Nat.cast_one, a, b]
          constructor
          · intro ⟨h0, h1⟩; by_cases hta : t ≤ m * step
            · exact Or.inl ⟨h0, hta⟩
            · exact Or.inr ⟨le_of_not_ge hta, h1⟩
          · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
            · exact ⟨h0, h1.trans (by linarith)⟩
            · exact ⟨ha_nn.trans h0, h1⟩
        rw [hunion]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      · dsimp [β]; rw [ite_eq_left ha_nn, hβm_0]
      · intro t ht
        dsimp [β]
        by_cases hta : t ≤ a
        · rw [ite_eq_left hta]; exact hβm_eq t ⟨ht.1, hta⟩
        · rw [ite_eq_right hta]
          have ht_ab : t ∈ Icc a b := ⟨le_of_not_ge hta, by simpa [b] using ht.2⟩
          have h1 := hβm_eq a ⟨ha_nn, le_rfl⟩
          have h2 := hl0_spec (g t - g a) (hmap ht_ab)
          change (βm a : AddCircle T) + (l0 (g t - g a) : AddCircle T) = g t
          rw [h1, h2, add_sub_cancel]
  obtain ⟨β, hβ_cont, hβ_0, hβ_eq⟩ := hind N le_rfl
  have hNstep : (N : ℝ) * step = R := mul_div_cancel₀ R hN_pos.ne'
  rw [hNstep] at hβ_cont hβ_eq
  exact ⟨β, hβ_cont, hβ_0, hβ_eq⟩

/-- Uniqueness of continuous lifts to `ℝ` of a map `Icc 0 R → AddCircle T`. -/
private theorem eqOn_lift_addCircle_Icc {T : ℝ} (hT : 0 < T) {R : ℝ} (hR : 0 ≤ R)
    {β₁ β₂ : ℝ → ℝ} (hc₁ : ContinuousOn β₁ (Icc 0 R)) (hc₂ : ContinuousOn β₂ (Icc 0 R))
    (h0 : β₁ 0 = β₂ 0) (heq : ∀ t ∈ Icc 0 R, (β₁ t : AddCircle T) = (β₂ t : AddCircle T)) :
    EqOn β₁ β₂ (Icc 0 R) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hdiff_cont : ContinuousOn (fun t ↦ β₁ t - β₂ t) (Icc 0 R) := hc₁.sub hc₂
  have hdiff_int : ∀ t ∈ Icc 0 R, ∃ k : ℤ, β₁ t - β₂ t = k * T := fun t ht ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_iff_sub_mem (N := AddSubgroup.zmultiples T)).mp (heq t ht))
    exact ⟨k, by rw [← hk, zsmul_eq_mul]⟩
  have hconn : IsConnected ((fun t ↦ β₁ t - β₂ t) '' Icc 0 R) :=
    (isConnected_Icc hR).image _ hdiff_cont
  have hmem0 : (0 : ℝ) ∈ (fun t ↦ β₁ t - β₂ t) '' Icc 0 R :=
    ⟨0, left_mem_Icc.mpr hR, by simp [h0]⟩
  intro t ht
  have hsub := hdiff_int t ht
  by_contra hne
  have hd_ne : β₁ t - β₂ t ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨k, hk⟩ := hsub
  have hk_ne : k ≠ 0 := fun h0' ↦ hd_ne (by simp [hk, h0'])
  rcases lt_or_gt_of_ne hk_ne with hneg | hpos
  · have hlt : β₁ t - β₂ t ≤ -T := by
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith
    have hmem : -T / 2 ∈ Icc (β₁ t - β₂ t) (β₁ 0 - β₂ 0) := by
      simp [h0]; constructor <;> linarith
    obtain ⟨z, hz, hf⟩ := intermediate_value_Icc' ht.1 (hdiff_cont.mono (Icc_subset_Icc le_rfl ht.2)) hmem
    obtain ⟨m, hm⟩ := hdiff_int z ⟨hz.1, hz.2.trans ht.2⟩
    have : (m : ℝ) = -(1 / 2 : ℝ) := by nlinarith
    have h2 : (2 * m : ℤ) = -1 := by
      have : ((2 * m : ℤ) : ℝ) = (-1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have hge : T ≤ β₁ t - β₂ t := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have hmem : T / 2 ∈ Icc (β₁ 0 - β₂ 0) (β₁ t - β₂ t) := by
      simp [h0]; constructor <;> linarith
    obtain ⟨z, hz, hf⟩ := intermediate_value_Icc ht.1 (hdiff_cont.mono (Icc_subset_Icc le_rfl ht.2)) hmem
    obtain ⟨m, hm⟩ := hdiff_int z ⟨hz.1, hz.2.trans ht.2⟩
    have : (m : ℝ) = (1 / 2 : ℝ) := by nlinarith
    have h2 : (2 * m : ℤ) = 1 := by
      have : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- Global continuous lift `β : ℝ → ℝ` on `Ici 0` of `g : ℝ → AddCircle T`. -/
private theorem exists_lift_addCircle_Ici {T : ℝ} (hT : 0 < T)
    {g : ℝ → AddCircle T} (hg : Continuous g) {b₀ : ℝ} (hb₀ : (b₀ : AddCircle T) = g 0) :
    ∃ β : ℝ → ℝ, ContinuousOn β (Ici 0) ∧ β 0 = b₀ ∧
      ∀ t : ℝ, 0 ≤ t → (β t : AddCircle T) = g t := by
  have hex : ∀ n : ℕ, ∃ β : ℝ → ℝ, ContinuousOn β (Icc 0 (n : ℝ)) ∧ β 0 = b₀ ∧
      ∀ t ∈ Icc 0 (n : ℝ), (β t : AddCircle T) = g t :=
    fun n ↦ exists_lift_addCircle_Icc hT (Nat.cast_nonneg n) hg hb₀
  choose βn hβn_cont hβn_0 hβn_eq using hex
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (βn m) (βn n) (Icc 0 (m : ℝ)) := fun m n hmn ↦
    eqOn_lift_addCircle_Icc hT (Nat.cast_nonneg m) (hβn_cont m)
      ((hβn_cont n).mono (Icc_subset_Icc le_rfl (Nat.cast_le.mpr hmn)))
      ((hβn_0 m).trans (hβn_0 n).symm)
      (fun t ht ↦ (hβn_eq m t ht).trans (hβn_eq n t ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hmn)⟩).symm)
  let β : ℝ → ℝ := fun t ↦ βn (Nat.ceil t) t
  refine ⟨β, ?_, ?_, ?_⟩
  · intro t ht
    let N : ℕ := Nat.ceil t + 1
    have hlt : t < (N : ℝ) := by
      have := Nat.le_ceil t; dsimp [N]; push_cast; linarith
    have heq_on : EqOn β (βn N) (Icc 0 (N : ℝ)) := fun s hs ↦ by
      have hceil : Nat.ceil s ≤ N := Nat.ceil_le.mpr hs.2
      exact hagree (Nat.ceil s) N hceil ⟨hs.1, Nat.le_ceil s⟩
    have hnhds : Icc 0 (N : ℝ) ∈ 𝓝[Ici 0] t := by
      have h := inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds hlt)
      rwa [Ici_inter_Iic] at h
    exact ((hβn_cont N).congr heq_on t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
  · simp [β, hβn_0 0]
  · intro t ht
    exact hβn_eq (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩

/-- Local chart lift of `p : C → AddCircle T` around `x : C`, packaged as a clean lemma. -/
private theorem exists_local_chart_lift {C : Type*} [TopologicalSpace C] [T2Space C]
    [ChartedSpace ℝ C] {T : ℝ} (hT : 0 < T) (hc : AddCircle T ≃ₜ C) (x : C) :
    ∃ (ε : ℝ) (f : ℝ → ℝ),
      0 < ε ∧
      Ioo (chartAt ℝ x x - ε) (chartAt ℝ x x + ε) ⊆ (chartAt ℝ x).target ∧
      ContinuousOn f (Ioo (chartAt ℝ x x - ε) (chartAt ℝ x x + ε)) ∧
      (∀ u ∈ Ioo (chartAt ℝ x x - ε) (chartAt ℝ x x + ε),
        (f u : AddCircle T) = hc.symm ((chartAt ℝ x).symm u)) ∧
      (StrictMonoOn f (Ioo (chartAt ℝ x x - ε) (chartAt ℝ x x + ε)) ∨
        StrictAntiOn f (Ioo (chartAt ℝ x x - ε) (chartAt ℝ x x + ε))) := by
  classical
  have : Fact (0 < T) := ⟨hT⟩
  let p : C → AddCircle T := hc.symm
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (p x)
  have hOE := isOpenEmbedding_coe_addCircle_Ioo hT t₀
  let W : Set (AddCircle T) := range (fun t : Ioo (t₀ - T / 4) (t₀ + T / 4) ↦ (t.val : AddCircle T))
  have hW_open : IsOpen W := hOE.isOpen_range
  let ch := chartAt ℝ x
  have hx_src : x ∈ ch.source := mem_chart_source ℝ x
  let S : Set ℝ := ch.target ∩ ch.symm ⁻¹' (p ⁻¹' W)
  have hS_open : IsOpen S := ch.isOpen_inter_preimage_symm (hW_open.preimage hc.symm.continuous)
  have hpx_W : p x ∈ W := ⟨⟨t₀, by linarith, by linarith⟩, ht₀⟩
  have hcx_S : ch x ∈ S := ⟨ch.map_source hx_src, by
    change p (ch.symm (ch x)) ∈ W; rw [ch.left_inv hx_src]; exact hpx_W⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open (ch x) hcx_S
  have hI_sub : Ioo (ch x - ε) (ch x + ε) ⊆ S := fun u hu ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  let g_inv : AddCircle T → ℝ := fun z ↦
    if hz : z ∈ W then (hOE.toHomeomorph.symm ⟨z, hz⟩).val else t₀
  have hg_inv_cont : ContinuousOn g_inv W := by
    intro z hz
    have h1 : ContinuousAt (fun w : W ↦ (hOE.toHomeomorph.symm w).val) ⟨z, hz⟩ :=
      continuous_subtype_val.continuousAt.comp hOE.toHomeomorph.symm.continuous.continuousAt
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    obtain ⟨r, hr, hball'⟩ := Metric.continuousAt_iff.mp h1 η hη
    exact ⟨r, hr, fun w hwW hwr ↦ by
      simp only [g_inv, dite_eq_left hwW, dite_eq_left hz]
      exact hball' hwr⟩
  let f : ℝ → ℝ := fun u ↦ g_inv (p (ch.symm u))
  have hf_cont : ContinuousOn f (Ioo (ch x - ε) (ch x + ε)) :=
    hg_inv_cont.comp
      (hc.symm.continuous.continuousOn.comp (ch.symm.continuousOn.mono fun u hu ↦ (hI_sub hu).1)
        (mapsTo_univ _ _))
      (fun u hu ↦ (hI_sub hu).2)
  have hf_spec : ∀ u ∈ Ioo (ch x - ε) (ch x + ε), (f u : AddCircle T) = p (ch.symm u) := by
    intro u hu
    have huW : p (ch.symm u) ∈ W := (hI_sub hu).2
    dsimp only [f, g_inv]
    rw [dite_eq_left huW]
    exact congrArg Subtype.val (hOE.toHomeomorph.apply_symm_apply ⟨p (ch.symm u), huW⟩)
  refine ⟨ε, f, hε, fun u hu ↦ (hI_sub hu).1, hf_cont, hf_spec, ?_⟩
  apply strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Ioo (by linarith) hf_cont
  intro u₁ hu₁ u₂ hu₂ hf_eq
  have hp_eq : p (ch.symm u₁) = p (ch.symm u₂) := by
    rw [← hf_spec u₁ hu₁, ← hf_spec u₂ hu₂, hf_eq]
  have := congrArg ch (hc.symm.injective hp_eq)
  rw [ch.right_inv (hI_sub hu₁).1, ch.right_inv (hI_sub hu₂).1] at this
  exact this

/-- On a connected compact Hausdorff smooth 1-manifold `C` modeled on `ℝ` with a continuous
`T`-periodic bijection from `AddCircle T`, there exists a global `C^∞`, `(2 * π)`-periodic
immersion `γ : ℝ → C` injective on `Ioc 0 (2 * π)` with `γ '' Ioc 0 (2 * π) = univ`. -/
private theorem exists_smooth_periodic_immersion_of_connected_1d
    {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ChartedSpace ℝ C] [IsManifold 𝓘(ℝ, ℝ) ∞ C]
    {path : ℝ → C} {T : ℝ}
    (hT : 0 < T) (hcont : Continuous path) (hper : Periodic path T)
    (hinj : InjOn path (Ioc 0 T)) (hsurj : path '' Ioc 0 T = univ) :
    ∃ γ : ℝ → C,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ γ ∧
      Periodic γ (2 * Real.pi) ∧
      (∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ θ ≠ 0) ∧
      InjOn γ (Ioc 0 (2 * Real.pi)) ∧
      γ '' Ioc 0 (2 * Real.pi) = univ := by
  classical
  have : Fact (0 < T) := ⟨hT⟩
  -- Factor `path` through a homeomorphism `hc : AddCircle T ≃ₜ C`.
  let fAC : AddCircle T → C := hper.lift
  have hfAC_cont : Continuous fAC := continuous_quot_lift _ hcont
  have hfAC_surj : Surjective fAC := fun x ↦ by
    obtain ⟨t, _, rfl⟩ : x ∈ path '' Ioc 0 T := by rw [hsurj]; trivial
    exact ⟨(t : AddCircle T), rfl⟩
  have hfAC_inj : Injective fAC := by
    intro a b hab
    have hrep : ∀ z : AddCircle T, ∃ t ∈ Ioc 0 T, (t : AddCircle T) = z := fun z ↦ by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
      let k : ℤ := ⌈s / T⌉ - 1
      refine ⟨s - k * T, ?_, ?_⟩
      · have h1 : s / T ≤ ⌈s / T⌉ := Int.le_ceil _
        have h2 : (⌈s / T⌉ : ℝ) - 1 < s / T := by linarith [Int.ceil_lt_add_one (s / T)]
        have hk : (k : ℝ) = (⌈s / T⌉ : ℝ) - 1 := by simp [k]
        rw [hk]; constructor
        · have := mul_lt_mul_of_pos_right h2 hT; rw [div_mul_cancel₀ s hT.ne'] at this; linarith
        · have := mul_le_mul_of_nonneg_right h1 hT.le; rw [div_mul_cancel₀ s hT.ne'] at this; linarith
      · apply QuotientAddGroup.eq_iff_sub_mem.mpr
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, by rw [zsmul_eq_mul]; push_cast; ring⟩
    obtain ⟨t₁, ht₁, rfl⟩ := hrep a
    obtain ⟨t₂, ht₂, rfl⟩ := hrep b
    exact congrArg (fun t : ℝ ↦ (t : AddCircle T)) (hinj ht₁ ht₂ hab)
  let hc : AddCircle T ≃ₜ C :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fAC ⟨hfAC_inj, hfAC_surj⟩) hfAC_cont
  -- Oriented local lifts around each point of `C`.
  choose ε_c f_c hε_pos hI_tgt hf_cont hf_spec hf_mono using
    fun x : C ↦ exists_local_chart_lift hT hc x
  let orientSign : C → ℝ := fun x ↦
    if StrictMonoOn (f_c x) (Ioo (chartAt ℝ x x - ε_c x) (chartAt ℝ x x + ε_c x)) then 1 else -1
  have hsign_eq : ∀ x, orientSign x = 1 ∨ orientSign x = -1 := fun x ↦ by
    dsimp [orientSign]; split_ifs <;> simp
  have hsign_mono : ∀ x,
      StrictMonoOn (fun u ↦ orientSign x * f_c x u)
        (Ioo (chartAt ℝ x x - ε_c x) (chartAt ℝ x x + ε_c x)) := fun x ↦ by
    rcases hf_mono x with hm | ha
    · simp only [orientSign, ite_eq_left hm, one_mul]; exact hm
    · have hnot : ¬ StrictMonoOn (f_c x) (Ioo (chartAt ℝ x x - ε_c x) (chartAt ℝ x x + ε_c x)) := by
        intro hm'
        let u₁ := chartAt ℝ x x - ε_c x / 2
        let u₂ := chartAt ℝ x x + ε_c x / 2
        have h1 : u₁ ∈ Ioo (chartAt ℝ x x - ε_c x) (chartAt ℝ x x + ε_c x) :=
          ⟨by dsimp [u₁]; linarith [hε_pos x], by dsimp [u₁]; linarith [hε_pos x]⟩
        have h2 : u₂ ∈ Ioo (chartAt ℝ x x - ε_c x) (chartAt ℝ x x + ε_c x) :=
          ⟨by dsimp [u₂]; linarith [hε_pos x], by dsimp [u₂]; linarith [hε_pos x]⟩
        linarith [hm' h1 h2 (by dsimp [u₁, u₂]; linarith [hε_pos x]),
          ha h1 h2 (by dsimp [u₁, u₂]; linarith [hε_pos x])]
      simp only [orientSign, ite_eq_right hnot, neg_one_mul]
      exact fun u hu v hv huv ↦ neg_lt_neg (ha hu hv huv)
  -- Transition derivative sign compatibility on overlapping oriented charts.
  have htrans_pos : ∀ x z y : C,
      y ∈ (chartAt ℝ x).source → y ∈ (chartAt ℝ z).source →
      chartAt ℝ x y ∈ Ioo (chartAt ℝ x x - ε_c x) (chartAt ℝ x x + ε_c x) →
      chartAt ℝ z y ∈ Ioo (chartAt ℝ z z - ε_c z) (chartAt ℝ z z + ε_c z) →
      0 < orientSign x * orientSign z *
        deriv (chartAt ℝ z ∘ (chartAt ℝ x).symm) (chartAt ℝ x y) := by
    intro x z y hyx hyz hyIx hyIz
    let chx := chartAt ℝ x
    let chz := chartAt ℝ z
    let τ : ℝ → ℝ := chz ∘ chx.symm
    let u₀ : ℝ := chx y
    have hmem_src : u₀ ∈ (chx.symm.trans chz).source :=
      ⟨chx.map_source hyx, by change chx.symm (chx y) ∈ chz.source; rwa [chx.left_inv hyx]⟩
    have hτ_diff : DifferentiableAt ℝ τ u₀ :=
      (((contDiffGroupoid ∞ 𝓘(ℝ, ℝ)).compatible (chart_mem_atlas ℝ x) (chart_mem_atlas ℝ z)).1
        |>.contDiffAt (by simpa using (chx.symm.trans chz).open_source.mem_nhds hmem_src)).differentiableAt (by simp)
    have hτ_u₀ : τ u₀ = chz y := by change chz (chx.symm (chx y)) = chz y; rw [chx.left_inv hyx]
    have hτ_inv : DifferentiableAt ℝ (chx ∘ chz.symm) (τ u₀) := by
      have hmem_inv : τ u₀ ∈ (chz.symm.trans chx).source := by
        rw [hτ_u₀]
        exact ⟨chz.map_source hyz, by change chz.symm (chz y) ∈ chx.source; rwa [chz.left_inv hyz]⟩
      exact (((contDiffGroupoid ∞ 𝓘(ℝ, ℝ)).compatible (chart_mem_atlas ℝ z) (chart_mem_atlas ℝ x)).1
        |>.contDiffAt (by simpa using (chz.symm.trans chx).open_source.mem_nhds hmem_inv)).differentiableAt (by simp)
    have hτ_deriv_ne : deriv τ u₀ ≠ 0 := by
      have hev : ((chx ∘ chz.symm) ∘ τ) =ᶠ[𝓝 u₀] id := by
        filter_upwards [(chx.symm.trans chz).open_source.mem_nhds hmem_src] with u hu
        dsimp only [Function.comp_apply, id_eq, τ]
        have hu1 : u ∈ chx.target := hu.1
        have hu2 : chx.symm u ∈ chz.source := hu.2
        rw [chz.left_inv hu2, chx.right_inv hu1]
      have h1 : deriv ((chx ∘ chz.symm) ∘ τ) u₀ = 1 := by rw [hev.deriv_eq, deriv_id]
      have h2 := deriv_comp u₀ hτ_inv hτ_diff
      intro hz; rw [hz, mul_zero] at h2; linarith
    -- Small open interval `Icc (u₀ - δ) (u₀ + δ)` mapped into both oriented chart intervals.
    let O_u : Set ℝ := (chx.symm.trans chz).source ∩
      Ioo (chx x - ε_c x) (chx x + ε_c x) ∩ τ ⁻¹' Ioo (chz z - ε_c z) (chz z + ε_c z)
    have hO_nhds : O_u ∈ 𝓝 u₀ := by
      refine inter_mem (inter_mem ((chx.symm.trans chz).open_source.mem_nhds hmem_src)
        (isOpen_Ioo.mem_nhds hyIx)) ?_
      exact hτ_diff.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hτ_u₀ ▸ hyIz))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hO_nhds
    have hδ_in : ∀ u ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2), u ∈ O_u := fun u hu ↦
      hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    -- On `[u₀ - δ/2, u₀ + δ/2]`, `f_c z (τ u) - f_c x u` is constant (continuous into `zmultiples T`).
    have hfz_eq : ∀ u ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2),
        (f_c z (τ u) : AddCircle T) = (f_c x u : AddCircle T) := fun u hu ↦ by
      have hO := hδ_in u hu
      rw [hf_spec z (τ u) hO.2, hf_spec x u hO.1.2]
      dsimp only [τ]
      have hu2 : chx.symm u ∈ chz.source := hO.1.1.2
      exact congrArg hc.symm (chz.left_inv hu2)
    have hτ_cont : ContinuousOn τ (Icc (u₀ - δ / 2) (u₀ + δ / 2)) :=
      (((contDiffGroupoid ∞ 𝓘(ℝ, ℝ)).compatible (chart_mem_atlas ℝ x) (chart_mem_atlas ℝ z)).1
        |>.continuousOn).mono fun u hu ↦ by
        have h := (hδ_in u hu).1.1
        exact ⟨h, mem_range_self u⟩
    have hconst : ∀ u ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2),
        f_c z (τ u) - f_c x u = f_c z (τ u₀) - f_c x u₀ := by
      let a' := u₀ - δ / 2
      have ha' : a' ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2) := ⟨le_rfl, by dsimp [a']; linarith⟩
      have hu0_mem : u₀ ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2) := ⟨by linarith, by linarith⟩
      have h1_cont : ContinuousOn (fun s ↦ f_c z (τ (a' + s))) (Icc 0 δ) :=
        (hf_cont z).comp (hτ_cont.comp (continuousOn_const.add continuousOn_id) fun s hs ↦
          ⟨by dsimp [a']; linarith [hs.1], by dsimp [a']; linarith [hs.2]⟩)
          (fun s hs ↦ (hδ_in (a' + s) ⟨by dsimp [a']; linarith [hs.1],
            by dsimp [a']; linarith [hs.2]⟩).2)
      have h2_cont : ContinuousOn (fun s ↦ f_c x (a' + s) + (f_c z (τ a') - f_c x a')) (Icc 0 δ) :=
        ((hf_cont x).comp (continuousOn_const.add continuousOn_id) fun s hs ↦
          (hδ_in (a' + s) ⟨by dsimp [a']; linarith [hs.1], by dsimp [a']; linarith [hs.2]⟩).1.2).add
          continuousOn_const
      have h0_eq : f_c z (τ (a' + 0)) = f_c x (a' + 0) + (f_c z (τ a') - f_c x a') := by simp
      have hAC_eq : ∀ s ∈ Icc 0 δ,
          (f_c z (τ (a' + s)) : AddCircle T) =
            ((f_c x (a' + s) + (f_c z (τ a') - f_c x a')) : AddCircle T) := fun s hs ↦ by
        have hmem : a' + s ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2) :=
          ⟨by dsimp [a']; linarith [hs.1], by dsimp [a']; linarith [hs.2]⟩
        rw [hfz_eq (a' + s) hmem]
        have hsub : (f_c z (τ a') : AddCircle T) - (f_c x a' : AddCircle T) = 0 :=
          sub_eq_zero.mpr (hfz_eq a' ha')
        change (f_c x (a' + s) : AddCircle T) =
          (f_c x (a' + s) : AddCircle T) + ((f_c z (τ a') : AddCircle T) - (f_c x a' : AddCircle T))
        rw [hsub, add_zero]
      have hEqOn := eqOn_lift_addCircle_Icc hT hδ_pos.le h1_cont h2_cont h0_eq hAC_eq
      have heq_at : ∀ u ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2),
          f_c z (τ u) - f_c x u = f_c z (τ a') - f_c x a' := fun u hu ↦ by
        have hs : u - a' ∈ Icc 0 δ := ⟨by dsimp [a']; linarith [hu.1], by dsimp [a']; linarith [hu.2]⟩
        have h := hEqOn hs
        simp only [show a' + (u - a') = u by ring] at h
        linarith
      intro u hu
      exact (heq_at u hu).trans (heq_at u₀ hu0_mem).symm
    -- Now compare the sign of `deriv τ u₀` with `orientSign x * orientSign z`.
    rcases lt_or_gt_of_ne hτ_deriv_ne with hneg | hpos
    · have hτ_lt : ∀ᶠ u in 𝓝[>] u₀, τ u < τ u₀ := by
        have hslope := hτ_diff.hasDerivAt.tendsto_slope_zero_right
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (τ (u₀ + t) - τ u₀) < 0 :=
          hslope.eventually (Iio_mem_nhds hneg)
        have hmap : Tendsto (fun u : ℝ ↦ u - u₀) (𝓝[>] u₀) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Tendsto (fun u : ℝ ↦ u - u₀) (𝓝 u₀) (𝓝 0) := by
              have h := (continuous_sub_right u₀).tendsto u₀
              rwa [sub_self] at h
            exact hc.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu
            exact sub_pos.mpr hu
        filter_upwards [hmap.eventually hev, self_mem_nhdsWithin] with u hu hgt
        simp only [smul_eq_mul, add_sub_cancel] at hu
        have hpos_d : 0 < u - u₀ := sub_pos.mpr hgt
        have := mul_neg_of_neg_of_pos hu hpos_d
        have hcancel : (u - u₀)⁻¹ * (τ u - τ u₀) * (u - u₀) = τ u - τ u₀ := by
          field_simp [hpos_d.ne']
        linarith
      have hboth : ∃ u ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2), u₀ < u ∧ τ u < τ u₀ := by
        have hmem_I : Icc (u₀ - δ / 2) (u₀ + δ / 2) ∈ 𝓝[>] u₀ :=
          mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        obtain ⟨u, hu1, hu2, hu3⟩ := (Filter.Eventually.and hmem_I
          (Filter.Eventually.and self_mem_nhdsWithin hτ_lt)).exists
        exact ⟨u, hu1, hu2, hu3⟩
      obtain ⟨u, hu_I, hu_gt, hτu_lt⟩ := hboth
      have hm_x := hsign_mono x (hδ_in u₀ ⟨by linarith, by linarith⟩).1.2 (hδ_in u hu_I).1.2 hu_gt
      have hm_z := hsign_mono z (hδ_in u hu_I).2 (hδ_in u₀ ⟨by linarith, by linarith⟩).2 hτu_lt
      have hdiff := hconst u hu_I
      have hmul_eq : orientSign z * (f_c z (τ u₀) - f_c z (τ u)) =
          orientSign z * (f_c x u₀ - f_c x u) := by congr 1; linarith
      have hs_opp : orientSign x * orientSign z = -1 := by
        rcases hsign_eq x with hx | hx <;> rcases hsign_eq z with hz | hz <;>
          simp only [hx, hz, one_mul, neg_one_mul] at hm_x hm_z hmul_eq ⊢ <;> linarith
      rw [hs_opp]; linarith
    · have hτ_gt : ∀ᶠ u in 𝓝[>] u₀, τ u₀ < τ u := by
        have hslope := hτ_diff.hasDerivAt.tendsto_slope_zero_right
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (τ (u₀ + t) - τ u₀) :=
          hslope.eventually (Ioi_mem_nhds hpos)
        have hmap : Tendsto (fun u : ℝ ↦ u - u₀) (𝓝[>] u₀) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Tendsto (fun u : ℝ ↦ u - u₀) (𝓝 u₀) (𝓝 0) := by
              have h := (continuous_sub_right u₀).tendsto u₀
              rwa [sub_self] at h
            exact hc.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu
            exact sub_pos.mpr hu
        filter_upwards [hmap.eventually hev, self_mem_nhdsWithin] with u hu hgt
        simp only [smul_eq_mul, add_sub_cancel] at hu
        have hpos_d : 0 < u - u₀ := sub_pos.mpr hgt
        have := mul_pos hu hpos_d
        have hcancel : (u - u₀)⁻¹ * (τ u - τ u₀) * (u - u₀) = τ u - τ u₀ := by
          field_simp [hpos_d.ne']
        linarith
      have hboth : ∃ u ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2), u₀ < u ∧ τ u₀ < τ u := by
        have hmem_I : Icc (u₀ - δ / 2) (u₀ + δ / 2) ∈ 𝓝[>] u₀ :=
          mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        obtain ⟨u, hu1, hu2, hu3⟩ := (Filter.Eventually.and hmem_I
          (Filter.Eventually.and self_mem_nhdsWithin hτ_gt)).exists
        exact ⟨u, hu1, hu2, hu3⟩
      obtain ⟨u, hu_I, hu_gt, hτu_gt⟩ := hboth
      have hm_x := hsign_mono x (hδ_in u₀ ⟨by linarith, by linarith⟩).1.2 (hδ_in u hu_I).1.2 hu_gt
      have hm_z := hsign_mono z (hδ_in u₀ ⟨by linarith, by linarith⟩).2 (hδ_in u hu_I).2 hτu_gt
      have hdiff := hconst u hu_I
      have hmul_eq : orientSign z * (f_c z (τ u) - f_c z (τ u₀)) =
          orientSign z * (f_c x u - f_c x u₀) := by congr 1; linarith
      have hs_same : orientSign x * orientSign z = 1 := by
        rcases hsign_eq x with hx | hx <;> rcases hsign_eq z with hz | hz <;>
          simp only [hx, hz, one_mul, neg_one_mul] at hm_x hm_z hmul_eq ⊢ <;> linarith
      rw [hs_same]; linarith
  -- Global `C^∞` Riemannian metric on `C` (via TauCeti).
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric
    (IB := 𝓘(ℝ, ℝ)) (n := (⊤ : ℕ∞)) (F := ℝ) (E := (TangentSpace 𝓘(ℝ, ℝ) : C → Type _))
  -- Define the global oriented unit vector field `V` on `C`.
  let vRaw (x y : C) : TangentSpace 𝓘(ℝ, ℝ) y :=
    orientSign x • ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (chartAt ℝ x).symm (chartAt ℝ x y) : ℝ →L[ℝ] ℝ) (1 : ℝ))
  let V (y : C) : TangentSpace 𝓘(ℝ, ℝ) y :=
    (Real.sqrt (g.inner y (vRaw y y) (vRaw y y)))⁻¹ • vRaw y y
  -- Prove `vRaw x y` and `vRaw z y` are positive scalar multiples on every oriented overlap.
  have hvRaw_rel : ∀ x z y : C,
      y ∈ (chartAt ℝ x).source → y ∈ (chartAt ℝ z).source →
      chartAt ℝ x y ∈ Ioo (chartAt ℝ x x - ε_c x) (chartAt ℝ x x + ε_c x) →
      chartAt ℝ z y ∈ Ioo (chartAt ℝ z z - ε_c z) (chartAt ℝ z z + ε_c z) →
      ∃ c : ℝ, 0 < c ∧ vRaw x y = c • vRaw z y := by
    intro x z y hyx hyz hyIx hyIz
    let chx := chartAt ℝ x
    let chz := chartAt ℝ z
    let τ : ℝ → ℝ := chz ∘ chx.symm
    let u₀ : ℝ := chx y
    have hpos := htrans_pos x z y hyx hyz hyIx hyIz
    have hmem_src : u₀ ∈ (chx.symm.trans chz).source :=
      ⟨chx.map_source hyx, by change chx.symm (chx y) ∈ chz.source; rwa [chx.left_inv hyx]⟩
    have hτ_diff : DifferentiableAt ℝ τ u₀ :=
      (((contDiffGroupoid ∞ 𝓘(ℝ, ℝ)).compatible (chart_mem_atlas ℝ x) (chart_mem_atlas ℝ z)).1
        |>.contDiffAt (by simpa using (chx.symm.trans chz).open_source.mem_nhds hmem_src)).differentiableAt (by simp)
    have hτ_u₀ : τ u₀ = chz y := by change chz (chx.symm (chx y)) = chz y; rw [chx.left_inv hyx]
    have hev : chx.symm =ᶠ[𝓝 u₀] (chz.symm ∘ τ) := by
      filter_upwards [(chx.symm.trans chz).open_source.mem_nhds hmem_src] with u hu
      change chx.symm u = chz.symm (chz (chx.symm u))
      exact (chz.left_inv hu.2).symm
    have hchz_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (τ u₀) := by
      rw [hτ_u₀]
      exact (mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, ℝ)) (chart_mem_atlas ℝ z) (chz.map_source hyz))
    have hchain : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chx.symm u₀ : ℝ →L[ℝ] ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (τ u₀) : ℝ →L[ℝ] ℝ).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ u₀ : ℝ →L[ℝ] ℝ) := by
      rw [hev.mfderiv_eq]
      exact mfderiv_comp u₀ hchz_md hτ_diff.mdifferentiableAt
    have hτ_mf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ u₀ : ℝ →L[ℝ] ℝ) (1 : ℝ) = deriv τ u₀ := by
      have hmf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ u₀ : ℝ →L[ℝ] ℝ) = fderiv ℝ τ u₀ := by
        ext; simp [mfderiv, hτ_diff.mdifferentiableAt, writtenInExtChartAt, fderivWithin_univ]; rfl
      rw [hmf]; rfl
    refine ⟨orientSign x * orientSign z * deriv τ u₀, hpos, ?_⟩
    dsimp only [vRaw]
    have h1 := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M (1 : ℝ)) hchain
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chx.symm u₀ : ℝ →L[ℝ] ℝ) (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (τ u₀) : ℝ →L[ℝ] ℝ)
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ u₀ : ℝ →L[ℝ] ℝ) (1 : ℝ)) at h1
    rw [hτ_mf, hτ_u₀] at h1
    change orientSign x • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chx.symm u₀ : ℝ →L[ℝ] ℝ) (1 : ℝ) =
      (orientSign x * orientSign z * deriv τ u₀) •
        (orientSign z • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (chz y) : ℝ →L[ℝ] ℝ) (1 : ℝ))
    have hsmul : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (chz y) : ℝ →L[ℝ] ℝ) (deriv τ u₀) =
        deriv τ u₀ • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (chz y) : ℝ →L[ℝ] ℝ) (1 : ℝ) := by
      have h : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (chz y) : ℝ →L[ℝ] ℝ) (deriv τ u₀ • (1 : ℝ)) =
          deriv τ u₀ • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (chz y) : ℝ →L[ℝ] ℝ) (1 : ℝ) :=
        map_smul _ _ _
      rwa [smul_eq_mul, mul_one] at h
    have hlhs : orientSign x • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chx.symm u₀ : ℝ →L[ℝ] ℝ) (1 : ℝ) =
        (orientSign x * deriv τ u₀) • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (chz y) : ℝ →L[ℝ] ℝ) (1 : ℝ) := by
      rw [← smul_smul, ← hsmul]
      exact congrArg (orientSign x • ·) h1
    have hrhs : (orientSign x * orientSign z * deriv τ u₀) •
        (orientSign z • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (chz y) : ℝ →L[ℝ] ℝ) (1 : ℝ)) =
        (orientSign x * deriv τ u₀) • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) chz.symm (chz y) : ℝ →L[ℝ] ℝ) (1 : ℝ) := by
      rw [smul_smul]
      congr 1
      have hsq : orientSign z * orientSign z = 1 := by
        rcases hsign_eq z with h | h <;> rw [h] <;> norm_num
      calc orientSign x * orientSign z * deriv τ u₀ * orientSign z
          = orientSign x * deriv τ u₀ * (orientSign z * orientSign z) := by ring
        _ = orientSign x * deriv τ u₀ := by rw [hsq, mul_one]
    exact hlhs.trans hrhs.symm
  have hch_symm_ne : ∀ y : C,
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (chartAt ℝ y).symm (chartAt ℝ y y) : ℝ →L[ℝ] ℝ) (1 : ℝ)) ≠ (0 : ℝ) := by
    intro y hz
    let ch := chartAt ℝ y
    have hy_src : y ∈ ch.source := mem_chart_source ℝ y
    have hmd_f : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (ch.symm (ch y)) := by
      rw [ch.left_inv hy_src]
      exact mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ)) (chart_mem_atlas ℝ y) hy_src
    have hmd_g : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch y) :=
      mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, ℝ)) (chart_mem_atlas ℝ y) (ch.map_source hy_src)
    have hev : (ch ∘ ch.symm) =ᶠ[𝓝 (ch y)] id := by
      filter_upwards [ch.open_target.mem_nhds (ch.map_source hy_src)] with u hu
      exact ch.right_inv hu
    have hchain := mfderiv_comp (ch y) hmd_f hmd_g
    have h1 := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M (1 : ℝ)) hchain
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    change (1 : ℝ) = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (ch.symm (ch y)) : ℝ →L[ℝ] ℝ)
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch y) : ℝ →L[ℝ] ℝ) (1 : ℝ)) at h1
    have h0 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (ch.symm (ch y)) : ℝ →L[ℝ] ℝ)
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch y) : ℝ →L[ℝ] ℝ) (1 : ℝ)) = 0 := by
      have hz' : ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch y) : ℝ →L[ℝ] ℝ) (1 : ℝ)) = 0 := hz
      rw [hz']
      exact (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (ch.symm (ch y)) : ℝ →L[ℝ] ℝ).map_zero
    rw [h0] at h1
    exact absurd h1 (one_ne_zero (α := ℝ))
  have hcomp_id_at : ∀ (x y : C) (hy : y ∈ (chartAt ℝ x).source),
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (chartAt ℝ x) y : ℝ →L[ℝ] ℝ)
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (chartAt ℝ x).symm (chartAt ℝ x y) : ℝ →L[ℝ] ℝ) (1 : ℝ)) = (1 : ℝ) := by
    intro x y hy
    let ch := chartAt ℝ x
    have hmd_g := mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, ℝ)) (chart_mem_atlas ℝ x) (ch.map_source hy)
    have hmd_f : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (ch.symm (ch y)) := by
      rw [ch.left_inv hy]
      exact mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ)) (chart_mem_atlas ℝ x) hy
    have hev : (ch ∘ ch.symm) =ᶠ[𝓝 (ch y)] id := by
      filter_upwards [ch.open_target.mem_nhds (ch.map_source hy)] with u hu
      exact ch.right_inv hu
    have hc1 := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M (1 : ℝ)) (mfderiv_comp (ch y) hmd_f hmd_g)
    rw [hev.mfderiv_eq, mfderiv_id] at hc1
    have hc2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (ch.symm (ch y)) : ℝ →L[ℝ] ℝ)
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch y) : ℝ →L[ℝ] ℝ) (1 : ℝ)) = (1 : ℝ) := by
      change (1 : ℝ) = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (ch.symm (ch y)) : ℝ →L[ℝ] ℝ)
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch y) : ℝ →L[ℝ] ℝ) (1 : ℝ)) at hc1
      exact hc1.symm
    exact (congrArg (fun z : C ↦ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch z : ℝ →L[ℝ] ℝ)
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch y) : ℝ →L[ℝ] ℝ) (1 : ℝ))) (ch.left_inv hy)).symm.trans hc2
  have hV_norm : ∀ y : C, g.inner y (V y) (V y) = 1 := by
    intro y
    have hraw_ne : vRaw y y ≠ 0 :=
      smul_ne_zero (by rcases hsign_eq y with h | h <;> linarith) (hch_symm_ne y)
    have hpos : 0 < g.inner y (vRaw y y) (vRaw y y) := g.pos y (vRaw y y) hraw_ne
    dsimp [V]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hs : 0 < Real.sqrt (g.inner y (vRaw y y) (vRaw y y)) := Real.sqrt_pos.mpr hpos
    field_simp [hs.ne']
    rw [Real.sq_sqrt hpos.le]
  have hV_ne : ∀ y : C, V y ≠ 0 := fun y hy ↦ by
    have h1 := hV_norm y; simp [hy] at h1
  -- Normalization of positive multiples agrees pointwise: `V` equals normalized `vRaw x` near `x`.
  have hV_eq_local : ∀ x y : C,
      y ∈ (chartAt ℝ x).source →
      chartAt ℝ x y ∈ Ioo (chartAt ℝ x x - ε_c x) (chartAt ℝ x x + ε_c x) →
      V y = (Real.sqrt (g.inner y (vRaw x y) (vRaw x y)))⁻¹ • vRaw x y := by
    intro x y hyx hyIx
    have hyy : y ∈ (chartAt ℝ y).source := mem_chart_source ℝ y
    have hyIy : chartAt ℝ y y ∈ Ioo (chartAt ℝ y y - ε_c y) (chartAt ℝ y y + ε_c y) :=
      ⟨by linarith [hε_pos y], by linarith [hε_pos y]⟩
    obtain ⟨c, hc_pos, hrel⟩ := hvRaw_rel x y y hyx hyy hyIx hyIy
    have hraw_ne : vRaw y y ≠ 0 :=
      smul_ne_zero (by rcases hsign_eq y with h | h <;> linarith) (hch_symm_ne y)
    have hg_pos : 0 < g.inner y (vRaw y y) (vRaw y y) := g.pos y (vRaw y y) hraw_ne
    dsimp only [V]
    rw [hrel]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hsq : Real.sqrt (c * (c * g.inner y (vRaw y y) (vRaw y y))) =
        c * Real.sqrt (g.inner y (vRaw y y) (vRaw y y)) := by
      rw [show c * (c * g.inner y (vRaw y y) (vRaw y y)) = c ^ 2 * g.inner y (vRaw y y) (vRaw y y) by ring,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
    rw [hsq, smul_smul]
    congr 1
    field_simp [hc_pos.ne', (Real.sqrt_pos.mpr hg_pos).ne']
  -- Smoothness of `V`: locally near every `x : C`, it equals the normalized chart basis field.
  have hV_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ℝ) C)) := by
    intro x
    let ch := chartAt ℝ x
    let U_x : Set C := ch.source ∩ ch ⁻¹' Ioo (ch x - ε_c x) (ch x + ε_c x)
    have hUx_open : IsOpen U_x :=
      ch.isOpen_inter_preimage isOpen_Ioo
    have hx_Ux : x ∈ U_x := ⟨mem_chart_source ℝ x, ⟨by linarith [hε_pos x], by linarith [hε_pos x]⟩⟩
    have hraw_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
        (fun y ↦ (⟨y, vRaw x y⟩ : TangentBundle 𝓘(ℝ, ℝ) C)) x := by
      have hch_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) ch x :=
        (contMDiffOn_chart (I := 𝓘(ℝ, ℝ)) (x := x)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source ℝ x))
      have hch_symm_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) ch.symm (ch x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℝ)) (x := x)).contMDiffAt
          (ch.open_target.mem_nhds (ch.map_source (mem_chart_source ℝ x)))
      have h1_sec : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
          (fun y ↦ (⟨ch y, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) x := by
        refine (Bundle.contMDiffAt_totalSpace_iff (IB := 𝓘(ℝ, ℝ)) (F := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ))).mpr
          ⟨hch_at, ?_⟩
        exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp [trivializationAt])
      have htm_at : ContMDiffAt 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
          (tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm)
          (⟨ch x, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
        hch_symm_at.contMDiffAt_tangentMap (n := (⊤ : ℕ∞)) (m := (⊤ : ℕ∞)) (by simp)
      have htm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
          (fun y ↦ tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (⟨ch y, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) x :=
        htm_at.comp x h1_sec
      have htm_id : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
          (fun y ↦ (⟨y, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch y) : ℝ →L[ℝ] ℝ) (1 : ℝ)⟩ :
            TangentBundle 𝓘(ℝ, ℝ) C)) x := by
        refine htm.congr_of_eventuallyEq ?_
        filter_upwards [ch.open_source.mem_nhds (mem_chart_source ℝ x)] with y hy
        dsimp only [tangentMap]
        rw [ch.left_inv hy]
      exact (contMDiffAt_const (c := orientSign x)).smul_section htm_id
    have hg_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun y ↦ g.inner y (vRaw x y) (vRaw x y)) x := by
      have hg_sec : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (⊤ : ℕ∞)
          (fun y ↦ Bundle.TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) y (g.inner y)) x :=
        g.contMDiff.contMDiffAt
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (⊤ : ℕ∞)
          (fun y ↦ Bundle.TotalSpace.mk' (ℝ →L[ℝ] ℝ) y (g.inner y (vRaw x y))) x :=
        hg_sec.clm_bundle_apply hraw_sm
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (⊤ : ℕ∞)
          (fun y ↦ Bundle.TotalSpace.mk' ℝ y (g.inner y (vRaw x y) (vRaw x y))) x :=
        h1.clm_bundle_apply hraw_sm
      exact ((Bundle.contMDiffAt_totalSpace_iff (IB := 𝓘(ℝ, ℝ)) (F := ℝ) (E := fun _ : C ↦ ℝ)).mp h2).2.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [trivializationAt])
    have hg_pos : 0 < g.inner x (vRaw x x) (vRaw x x) :=
      g.pos x (vRaw x x) (smul_ne_zero (by rcases hsign_eq x with h | h <;> linarith) (hch_symm_ne x))
    have hnorm_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
        (fun y ↦ (Real.sqrt (g.inner y (vRaw x y) (vRaw x y)))⁻¹) x := by
      have hsqrt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
          (fun y ↦ Real.sqrt (g.inner y (vRaw x y) (vRaw x y))) x :=
        (Real.contDiffAt_sqrt hg_pos.ne').contMDiffAt.comp x hg_sm
      exact hsqrt.inv₀ (Real.sqrt_pos.mpr hg_pos).ne'
    have hloc_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
        (fun y ↦ (⟨y, (Real.sqrt (g.inner y (vRaw x y) (vRaw x y)))⁻¹ • vRaw x y⟩ :
          TangentBundle 𝓘(ℝ, ℝ) C)) x :=
      hnorm_sm.smul_section hraw_sm
    have hev : (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ℝ) C)) =ᶠ[𝓝 x]
        (fun y ↦ (⟨y, (Real.sqrt (g.inner y (vRaw x y) (vRaw x y)))⁻¹ • vRaw x y⟩ :
          TangentBundle 𝓘(ℝ, ℝ) C)) := by
      filter_upwards [hUx_open.mem_nhds hx_Ux] with y hy
      exact congrArg (fun v ↦ (⟨y, v⟩ : TangentBundle 𝓘(ℝ, ℝ) C)) (hV_eq_local x y hy.1 hy.2)
    exact hloc_sm.congr_of_eventuallyEq hev
  have hV1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ℝ) C)) := hV_smooth.of_le (by simp)
  have hV_comp : IsCompleteVectorField V := isCompleteVectorField_of_compactSpace hV1
  let Φ : Flow ℝ C := globalFlow V hV1 hV_comp
  let x₀ : C := path 0
  let α : ℝ → C := fun t ↦ Φ t x₀
  have hα_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) α :=
    (contMDiff_globalFlow_uncurry hV_comp le_top hV_smooth).comp
      (contMDiff_id.prodMk contMDiff_const)
  have hα_curve : IsMIntegralCurve α V := isMIntegralCurve_globalFlow hV1 hV_comp x₀
  have hα_imm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t ≠ 0 := by
    intro t hz
    have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t : ℝ →L[ℝ] ℝ) (1 : ℝ) = V (α t) := by
      have hm := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M (1 : ℝ)) (hα_curve t).mfderiv
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t : ℝ →L[ℝ] ℝ) (1 : ℝ) =
        ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • V (α t) at hm
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, one_smul] at hm
      exact hm
    rw [hz] at h2
    exact hV_ne (α t) h2.symm
  -- Lift `hc.symm ∘ α : ℝ → AddCircle T` continuously to `β : ℝ → ℝ` on `Ici 0`.
  have hα0_eq : ((0 : ℝ) : AddCircle T) = hc.symm (α 0) := by
    have : α 0 = x₀ := Φ.map_zero_apply x₀
    rw [this]
    change ((0 : ℝ) : AddCircle T) = hc.symm (hc ((0 : ℝ) : AddCircle T))
    exact (hc.symm_apply_apply _).symm
  obtain ⟨β, hβ_cont, hβ_0, hβ_eq⟩ :=
    exists_lift_addCircle_Ici hT (hc.symm.continuous.comp hα_smooth.continuous) hα0_eq
  -- Locally at every `t ≥ 0`, `ch_{α t} ∘ α` has strictly positive derivative, so `β` is strictly increasing.
  have hβ_strict : StrictMonoOn β (Ici 0) := by
    have hloc_inc : ∀ t : ℝ, 0 ≤ t → ∃ δ > 0,
        ∀ s, 0 ≤ s → |s - t| < δ → (t < s → β t < β s) ∧ (s < t → β s < β t) := by
      intro t ht
      let x := α t
      let ch := chartAt ℝ x
      have hx_src : x ∈ ch.source := mem_chart_source ℝ x
      have hcoord_deriv : 0 < orientSign x * deriv (ch ∘ α) t := by
        have hmd_α : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t := hα_smooth.mdifferentiable (by simp) t
        have hmd_ch : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x :=
          mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ)) (chart_mem_atlas ℝ x) hx_src
        have hchain : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t : ℝ →L[ℝ] ℝ) (1 : ℝ) =
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ) (V x) := by
          have hc := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M (1 : ℝ)) (mfderiv_comp t hmd_ch hmd_α)
          have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t : ℝ →L[ℝ] ℝ) (1 : ℝ) = V x := by
            have hm := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M (1 : ℝ)) (hα_curve t).mfderiv
            change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t : ℝ →L[ℝ] ℝ) (1 : ℝ) =
              ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • V (α t) at hm
            rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, one_smul] at hm
            exact hm
          change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t : ℝ →L[ℝ] ℝ) (1 : ℝ) =
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ)
              ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t : ℝ →L[ℝ] ℝ) (1 : ℝ)) at hc
          rwa [h1] at hc
        have hpos_g : 0 < g.inner x (vRaw x x) (vRaw x x) :=
          g.pos x (vRaw x x) (smul_ne_zero (by rcases hsign_eq x with h | h <;> linarith) (hch_symm_ne x))
        have hV_val : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ) (V x) =
            orientSign x * (Real.sqrt (g.inner x (vRaw x x) (vRaw x x)))⁻¹ := by
          let a : ℝ := (Real.sqrt (g.inner x (vRaw x x) (vRaw x x)))⁻¹
          have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ) (a • vRaw x x) =
              a • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ) (vRaw x x) :=
            ContinuousLinearMap.map_smul _ _ _
          have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ) (vRaw x x) = orientSign x := by
            have h' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ)
                (orientSign x • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch x) : ℝ →L[ℝ] ℝ) (1 : ℝ)) =
                orientSign x • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ)
                  ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch x) : ℝ →L[ℝ] ℝ) (1 : ℝ)) :=
              ContinuousLinearMap.map_smul _ _ _
            have hrhs : orientSign x • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ)
                ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch x) : ℝ →L[ℝ] ℝ) (1 : ℝ)) = orientSign x := by
              rw [hcomp_id_at x x hx_src]
              exact mul_one (orientSign x)
            exact h'.trans hrhs
          have hfin : a • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch x : ℝ →L[ℝ] ℝ) (vRaw x x) = orientSign x * a := by
            rw [h2]; exact mul_comm a (orientSign x)
          exact h1.trans hfin
        have hderiv_eq : deriv (ch ∘ α) t = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t : ℝ →L[ℝ] ℝ) (1 : ℝ) := by
          have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t := hmd_ch.comp t hmd_α
          have hmf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t : ℝ →L[ℝ] ℝ) = fderiv ℝ (ch ∘ α) t := by
            ext; simp [mfderiv, hmd, writtenInExtChartAt, fderivWithin_univ]; rfl
          rw [hmf]; rfl
        rw [hderiv_eq, hchain, hV_val]
        have hsq : orientSign x * orientSign x = 1 := by
          rcases hsign_eq x with h | h <;> rw [h] <;> norm_num
        nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr hpos_g)]
      have hch_α_diff : DifferentiableAt ℝ (ch ∘ α) t := by
        have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t :=
          (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ)) (chart_mem_atlas ℝ x) hx_src).comp t
            (hα_smooth.mdifferentiable (by simp) t)
        exact mdifferentiableAt_iff_differentiableAt.mp hmd
      let U_t : Set ℝ := α ⁻¹' (ch.source ∩ ch ⁻¹' Ioo (ch x - ε_c x) (ch x + ε_c x))
      have hUt_open : IsOpen U_t :=
        (ch.isOpen_inter_preimage isOpen_Ioo).preimage hα_smooth.continuous
      have ht_Ut : t ∈ U_t := ⟨hx_src, ⟨by linarith [hε_pos x], by linarith [hε_pos x]⟩⟩
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hUt_open t ht_Ut
      have hslope_pos : ∀ᶠ s in 𝓝 t, s ≠ t →
          0 < orientSign x * ((ch (α s) - ch (α t)) / (s - t)) := by
        have hsd := (hch_α_diff.hasDerivAt.const_mul (orientSign x)).tendsto_slope_zero
        have hev := hsd.eventually (Ioi_mem_nhds hcoord_deriv)
        have hmap : Tendsto (fun s ↦ s - t) (𝓝[≠] t) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 0) := by
              have h := (continuous_sub_right t).tendsto t
              rwa [sub_self] at h
            exact hc.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact sub_ne_zero.mpr hs
        filter_upwards [eventually_nhdsWithin_iff.mp (hmap.eventually hev)] with s hs hne
        have h' := hs hne
        simp only [smul_eq_mul, add_sub_cancel, Function.comp_apply] at h'
        have h1 : (s - t)⁻¹ * (orientSign x * ch (α s) - orientSign x * ch (α t)) =
            orientSign x * ((ch (α s) - ch (α t)) / (s - t)) := by ring
        rw [h1] at h'
        exact h'
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hslope_pos
      let δ := min δ₁ δ₂
      refine ⟨δ, lt_min hδ₁ hδ₂, fun s hs hst ↦ ?_⟩
      -- Helper bounding `|min s t + w - t| < δ₁` for `w ∈ [0, max s t - min s t]`.
      have hmid_dist : ∀ w ∈ Icc 0 (max s t - min s t), |min s t + w - t| < δ₁ := by
        intro w hw
        have hst1 : |min s t - t| < δ := by
          rcases min_choice s t with hm | hm
          · rw [hm]; exact hst
          · rw [hm, sub_self, abs_zero]; exact lt_min hδ₁ hδ₂
        have hst2 : |max s t - t| < δ := by
          rcases max_choice s t with hm | hm
          · rw [hm]; exact hst
          · rw [hm, sub_self, abs_zero]; exact lt_min hδ₁ hδ₂
        rw [abs_lt] at hst1 hst2 ⊢
        constructor <;> linarith [hw.1, hw.2, min_le_left δ₁ δ₂]
      -- `β` and `f_c x ∘ ch ∘ α` differ by a constant on `[min s t, max s t]`.
      have hconst_st : ∀ u ∈ Icc (min s t) (max s t),
          β u - f_c x (ch (α u)) = β t - f_c x (ch (α t)) := by
        have h1_c : ContinuousOn (fun w ↦ β (min s t + w)) (Icc 0 (max s t - min s t)) :=
          hβ_cont.comp (continuousOn_const.add continuousOn_id) fun w hw ↦
            by have : 0 ≤ min s t := le_min hs ht; exact show 0 ≤ min s t + w by linarith [hw.1]
        have h2_c : ContinuousOn (fun w ↦ f_c x (ch (α (min s t + w))) + (β (min s t) - f_c x (ch (α (min s t)))))
            (Icc 0 (max s t - min s t)) := by
          refine ((hf_cont x).comp ?_ ?_).add continuousOn_const
          · exact ch.continuousOn.comp (hα_smooth.continuous.comp (continuous_const.add continuous_id)).continuousOn
              fun w hw ↦ (hball₁ (by rw [Metric.mem_ball, Real.dist_eq]; exact hmid_dist w hw)).1
          · intro w hw
            exact (hball₁ (by rw [Metric.mem_ball, Real.dist_eq]; exact hmid_dist w hw)).2
        have hAC : ∀ w ∈ Icc 0 (max s t - min s t),
            (β (min s t + w) : AddCircle T) =
              ((f_c x (ch (α (min s t + w))) + (β (min s t) - f_c x (ch (α (min s t))))) : AddCircle T) := by
          intro w hw
          have hmem_U : min s t + w ∈ U_t :=
            hball₁ (by rw [Metric.mem_ball, Real.dist_eq]; exact hmid_dist w hw)
          have hfeq : (f_c x (ch (α (min s t + w))) : AddCircle T) = hc.symm (α (min s t + w)) := by
            rw [hf_spec x _ hmem_U.2, ch.left_inv hmem_U.1]
          have hfeq0 : (f_c x (ch (α (min s t))) : AddCircle T) = hc.symm (α (min s t)) := by
            have hm0 : min s t ∈ U_t := by
              rcases min_choice s t with hm | hm
              · rw [hm]; exact hball₁ (lt_of_lt_of_le hst (min_le_left δ₁ δ₂))
              · rw [hm]; exact ht_Ut
            rw [hf_spec x _ hm0.2, ch.left_inv hm0.1]
          have hnn : 0 ≤ min s t + w := by have : 0 ≤ min s t := le_min hs ht; linarith [hw.1]
          rw [hβ_eq _ hnn]
          change hc.symm (α (min s t + w)) =
            (f_c x (ch (α (min s t + w))) : AddCircle T) +
              ((β (min s t) : AddCircle T) - (f_c x (ch (α (min s t))) : AddCircle T))
          rw [hfeq, hβ_eq _ (le_min hs ht), hfeq0]
          simp [Function.comp_apply]
        have hEqOn := eqOn_lift_addCircle_Icc hT (sub_nonneg.mpr (min_le_max)) h1_c h2_c (by simp) hAC
        have hsat : ∀ u ∈ Icc (min s t) (max s t),
            β u - f_c x (ch (α u)) = β (min s t) - f_c x (ch (α (min s t))) := fun u hu ↦ by
          have := hEqOn ⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 _⟩
          simp only [show min s t + (u - min s t) = u by ring] at this
          linarith
        intro u hu
        exact (hsat u hu).trans (hsat t ⟨min_le_right s t, le_max_right s t⟩).symm
      have hs_I : s ∈ Icc (min s t) (max s t) := ⟨min_le_left s t, le_max_left s t⟩
      have hdiff := hconst_st s hs_I
      have hs_Ut : s ∈ U_t := hball₁ (lt_of_lt_of_le hst (min_le_left δ₁ δ₂))
      have hsl := hball₂ (lt_of_lt_of_le hst (min_le_right δ₁ δ₂))
      constructor
      · intro hlt
        have hpos_ch : 0 < orientSign x * (ch (α s) - ch (α t)) := by
          have h1 := hsl hlt.ne'
          have h2 : 0 < s - t := sub_pos.mpr hlt
          have := mul_pos h1 h2
          rwa [mul_assoc, div_mul_cancel₀ _ h2.ne'] at this
        have hmul : orientSign x * (β s - β t) =
            orientSign x * (f_c x (ch (α s)) - f_c x (ch (α t))) := by congr 1; linarith
        rcases hsign_eq x with hx | hx
        · rw [hx, one_mul] at hpos_ch hmul
          have hm := hsign_mono x ht_Ut.2 hs_Ut.2 (by linarith)
          simp only [hx, one_mul] at hm; linarith
        · rw [hx, neg_one_mul] at hpos_ch hmul
          have hm := hsign_mono x hs_Ut.2 ht_Ut.2 (by linarith)
          simp only [hx, neg_one_mul] at hm; linarith
      · intro hgt
        have hneg_ch : orientSign x * (ch (α s) - ch (α t)) < 0 := by
          have h1 := hsl hgt.ne
          have h2 : s - t < 0 := sub_neg.mpr hgt
          have := mul_neg_of_pos_of_neg h1 h2
          rwa [mul_assoc, div_mul_cancel₀ _ h2.ne] at this
        have hmul : orientSign x * (β s - β t) =
            orientSign x * (f_c x (ch (α s)) - f_c x (ch (α t))) := by congr 1; linarith
        rcases hsign_eq x with hx | hx
        · rw [hx, one_mul] at hneg_ch hmul
          have hm := hsign_mono x hs_Ut.2 ht_Ut.2 (by linarith)
          simp only [hx, one_mul] at hm; linarith
        · rw [hx, neg_one_mul] at hneg_ch hmul
          have hm := hsign_mono x ht_Ut.2 hs_Ut.2 (by linarith)
          simp only [hx, neg_one_mul] at hm; linarith
    -- Upgrade local strict monotonicity to global `StrictMonoOn β (Ici 0)`.
    intro a ha b hb hab
    by_contra hle; push Not at hle
    obtain ⟨δa, hδa_pos, hδa⟩ := hloc_inc a ha
    let a' : ℝ := min (a + δa / 2) b
    have hgt_a' : a < a' := lt_min (by linarith) hab
    have hlt_a'_le : a' ≤ b := min_le_right _ _
    let S_bad : Set ℝ := {t ∈ Icc a' b | β t ≤ β a}
    have hS_ne : S_bad.Nonempty := ⟨b, ⟨hlt_a'_le, le_rfl⟩, hle⟩
    have hS_bdd : BddBelow S_bad := ⟨a', fun _ ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S_bad :=
      (hβ_cont.mono (fun _ (ht : _ ∈ Icc a' b) ↦ le_trans ha (le_trans hgt_a'.le ht.1))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    let t₀ : ℝ := sInf S_bad
    have ht₀_mem : t₀ ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_nn : 0 ≤ t₀ := le_trans ha (le_trans hgt_a'.le ht₀_mem.1.1)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hloc_inc t₀ ht₀_nn
    let s : ℝ := max a (t₀ - δ₀ / 2)
    have hs_lt : s < t₀ := max_lt (lt_of_lt_of_le hgt_a' ht₀_mem.1.1) (by linarith)
    have hs_nn : 0 ≤ s := le_trans ha (le_max_left _ _)
    have hs_dist : |s - t₀| < δ₀ := by
      rw [abs_lt]; constructor <;> linarith [le_max_right a (t₀ - δ₀ / 2)]
    have hβs_lt : β s < β t₀ := (hδ₀ s hs_nn hs_dist).2 hs_lt
    have hβs_le : β s ≤ β a := le_trans hβs_lt.le ht₀_mem.2
    by_cases hsa : s < a + δa / 2
    · by_cases hs_eq : s = a
      · rw [hs_eq] at hβs_lt; linarith [ht₀_mem.2]
      · have hs_gt : a < s := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hs_eq)
        have hβa_lt := (hδa s hs_nn (by rw [abs_lt]; constructor <;> linarith)).1 hs_gt
        linarith
    · push Not at hsa
      have hs_bad : s ∈ S_bad := ⟨⟨le_trans (min_le_left _ _) hsa, le_trans hs_lt.le ht₀_mem.1.2⟩, hβs_le⟩
      exact not_lt_of_ge (csInf_le hS_bdd hs_bad) hs_lt
  -- Prove `β` is unbounded above on `Ici 0`, then apply IVT to get `L > 0` with `β L = T`.
  have hβ_unb : ∃ t : ℝ, 0 ≤ t ∧ T ≤ β t := by
    by_contra hall; push Not at hall
    have hbdd : BddAbove (β '' Ici 0) := ⟨T, by rintro _ ⟨t, ht, rfl⟩; exact (hall t ht).le⟩
    let L_lim : ℝ := sSup (β '' Ici 0)
    have hβ_tend : Tendsto β atTop (𝓝 L_lim) := by
      let β' : {x : ℝ // 0 ≤ x} → ℝ := fun t ↦ β t.1
      have hmono' : Monotone β' := fun a b hab ↦ hβ_strict.monotoneOn a.2 b.2 hab
      have hbdd' : BddAbove (Set.range β') := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨t.1, t.2, rfl⟩⟩
      have hrange_eq : Set.range β' = β '' Ici 0 := by
        ext r; constructor
        · rintro ⟨t, rfl⟩; exact ⟨t.1, t.2, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
      have hsup : ⨆ t, β' t = L_lim := by
        change sSup (Set.range β') = sSup (β '' Ici 0)
        rw [hrange_eq]
      have hmap : Tendsto (fun x : ℝ ↦ (⟨max 0 x, le_max_left _ _⟩ : {x : ℝ // 0 ≤ x})) atTop atTop :=
        tendsto_atTop.mpr fun a ↦ by
          filter_upwards [eventually_ge_atTop a.1] with x hx
          exact show a.1 ≤ max 0 x from le_trans hx (le_max_right _ _)
      have hcomp := (hsup ▸ tendsto_atTop_ciSup hmono' hbdd').comp hmap
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp [β', max_eq_right hx]
    let xstar : C := hc (L_lim : AddCircle T)
    have hα_tend : Tendsto α atTop (𝓝 xstar) := by
      have h1 : Tendsto (fun t ↦ hc (β t : AddCircle T)) atTop (𝓝 xstar) :=
        hc.continuous.continuousAt.tendsto.comp (continuous_quotient_mk'.continuousAt.tendsto.comp hβ_tend)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have heq : (β t : AddCircle T) = hc.symm (α t) := hβ_eq t ht
      rw [heq, hc.apply_symm_apply]
    let ch := chartAt ℝ xstar
    have hx_src : xstar ∈ ch.source := mem_chart_source ℝ xstar
    have hch_tend : Tendsto (ch ∘ α) atTop (𝓝 (ch xstar)) :=
      (ch.continuousAt hx_src).tendsto.comp hα_tend
    have hpos_d : ∃ c > 0, ∃ t₁ : ℝ, ∀ t ≥ t₁,
        α t ∈ ch.source ∧ c ≤ orientSign xstar * deriv (ch ∘ α) t := by
      let Ustar : Set C := ch.source ∩ ch ⁻¹' Ioo (ch xstar - ε_c xstar) (ch xstar + ε_c xstar)
      have hUstar_open : IsOpen Ustar := ch.isOpen_inter_preimage isOpen_Ioo
      have hx_Ustar : xstar ∈ Ustar :=
        ⟨hx_src, ⟨by linarith [hε_pos xstar], by linarith [hε_pos xstar]⟩⟩
      let h_fn : C → ℝ := fun y ↦ (Real.sqrt (g.inner y (vRaw xstar y) (vRaw xstar y)))⁻¹
      have hg_pos_star : 0 < g.inner xstar (vRaw xstar xstar) (vRaw xstar xstar) :=
        g.pos xstar (vRaw xstar xstar)
          (smul_ne_zero (by rcases hsign_eq xstar with h | h <;> linarith) (hch_symm_ne xstar))
      have hh_pos : 0 < h_fn xstar := inv_pos.mpr (Real.sqrt_pos.mpr hg_pos_star)
      have hraw_sm_star : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
          (fun y ↦ (⟨y, vRaw xstar y⟩ : TangentBundle 𝓘(ℝ, ℝ) C)) xstar := by
        have hch_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) ch xstar :=
          (contMDiffOn_chart (I := 𝓘(ℝ, ℝ)) (x := xstar)).contMDiffAt
            (ch.open_source.mem_nhds hx_src)
        have hch_symm_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) ch.symm (ch xstar) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℝ)) (x := xstar)).contMDiffAt
            (ch.open_target.mem_nhds (ch.map_source hx_src))
        have h1_sec : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
            (fun y ↦ (⟨ch y, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) xstar := by
          refine (Bundle.contMDiffAt_totalSpace_iff (IB := 𝓘(ℝ, ℝ)) (F := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ))).mpr
            ⟨hch_at, ?_⟩
          exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ by simp [trivializationAt])
        have htm_at : ContMDiffAt 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
            (tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm)
            (⟨ch xstar, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
          hch_symm_at.contMDiffAt_tangentMap (n := (⊤ : ℕ∞)) (m := (⊤ : ℕ∞)) (by simp)
        have htm_id : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (⊤ : ℕ∞)
            (fun y ↦ (⟨y, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch y) : ℝ →L[ℝ] ℝ) (1 : ℝ)⟩ :
              TangentBundle 𝓘(ℝ, ℝ) C)) xstar := by
          refine (htm_at.comp xstar h1_sec).congr_of_eventuallyEq ?_
          filter_upwards [ch.open_source.mem_nhds hx_src] with y hy
          dsimp only [Function.comp_apply, tangentMap]
          rw [ch.left_inv hy]
        exact (contMDiffAt_const (c := orientSign xstar)).smul_section htm_id
      have hh_cont : ContinuousAt h_fn xstar := by
        have hg_sec : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (⊤ : ℕ∞)
            (fun y ↦ Bundle.TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) y (g.inner y)) xstar :=
          g.contMDiff.contMDiffAt
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (⊤ : ℕ∞)
            (fun y ↦ Bundle.TotalSpace.mk' (ℝ →L[ℝ] ℝ) y (g.inner y (vRaw xstar y))) xstar :=
          hg_sec.clm_bundle_apply hraw_sm_star
        have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (⊤ : ℕ∞)
            (fun y ↦ Bundle.TotalSpace.mk' ℝ y (g.inner y (vRaw xstar y) (vRaw xstar y))) xstar :=
          h1.clm_bundle_apply hraw_sm_star
        have hgs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
            (fun y ↦ g.inner y (vRaw xstar y) (vRaw xstar y)) xstar :=
          ((Bundle.contMDiffAt_totalSpace_iff (IB := 𝓘(ℝ, ℝ)) (F := ℝ) (E := fun _ : C ↦ ℝ)).mp h2).2.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ by simp [trivializationAt])
        have hsq := (Real.contDiffAt_sqrt hg_pos_star.ne').contMDiffAt.comp xstar hgs
        exact hsq.continuousAt.inv₀ (Real.sqrt_pos.mpr hg_pos_star).ne'
      have hev_U : ∀ᶠ t in atTop, α t ∈ Ustar :=
        hα_tend.eventually (hUstar_open.mem_nhds hx_Ustar)
      have hev_h : ∀ᶠ t in atTop, h_fn xstar / 2 ≤ h_fn (α t) := by
        have h1 := (hh_cont.tendsto.comp hα_tend).eventually
          (Ici_mem_nhds (by linarith : h_fn xstar / 2 < h_fn xstar))
        exact h1
      obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hev_U.and hev_h)
      refine ⟨h_fn xstar / 2, by linarith, t₁, fun t ht ↦ ?_⟩
      obtain ⟨htU, hth⟩ := ht₁ t ht
      refine ⟨htU.1, ?_⟩
      have hmd_α : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t := hα_smooth.mdifferentiable (by simp) t
      have hmd_ch : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) :=
        mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ)) (chart_mem_atlas ℝ xstar) htU.1
      have hderiv_eq : deriv (ch ∘ α) t =
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t : ℝ →L[ℝ] ℝ) (1 : ℝ) := by
        have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t := hmd_ch.comp t hmd_α
        have hmf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t : ℝ →L[ℝ] ℝ) = fderiv ℝ (ch ∘ α) t := by
          ext; simp [mfderiv, hmd, writtenInExtChartAt, fderivWithin_univ]; rfl
        rw [hmf]; rfl
      have hchain : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t : ℝ →L[ℝ] ℝ) (1 : ℝ) =
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) : ℝ →L[ℝ] ℝ) (V (α t)) := by
        have hc := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M (1 : ℝ)) (mfderiv_comp t hmd_ch hmd_α)
        have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t : ℝ →L[ℝ] ℝ) (1 : ℝ) = V (α t) := by
          have hm := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M (1 : ℝ)) (hα_curve t).mfderiv
          change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t : ℝ →L[ℝ] ℝ) (1 : ℝ) =
            ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • V (α t) at hm
          rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, one_smul] at hm
          exact hm
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ch ∘ α) t : ℝ →L[ℝ] ℝ) (1 : ℝ) =
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) : ℝ →L[ℝ] ℝ)
            ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t : ℝ →L[ℝ] ℝ) (1 : ℝ)) at hc
        rwa [h1] at hc
      have hV_at : V (α t) = h_fn (α t) • vRaw xstar (α t) :=
        hV_eq_local xstar (α t) htU.1 htU.2
      have hsm1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) : ℝ →L[ℝ] ℝ)
          (h_fn (α t) • vRaw xstar (α t)) =
          h_fn (α t) * orientSign xstar := by
        have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) : ℝ →L[ℝ] ℝ)
            (h_fn (α t) • vRaw xstar (α t)) =
            h_fn (α t) • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) : ℝ →L[ℝ] ℝ) (vRaw xstar (α t)) :=
          ContinuousLinearMap.map_smul _ _ _
        have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) : ℝ →L[ℝ] ℝ) (vRaw xstar (α t)) =
            orientSign xstar := by
          have h' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) : ℝ →L[ℝ] ℝ)
              (orientSign xstar • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch (α t)) : ℝ →L[ℝ] ℝ) (1 : ℝ)) =
              orientSign xstar • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) : ℝ →L[ℝ] ℝ)
                ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch (α t)) : ℝ →L[ℝ] ℝ) (1 : ℝ)) :=
            ContinuousLinearMap.map_smul _ _ _
          have hrhs : orientSign xstar • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch (α t) : ℝ →L[ℝ] ℝ)
              ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ch.symm (ch (α t)) : ℝ →L[ℝ] ℝ) (1 : ℝ)) =
              orientSign xstar := by
            rw [hcomp_id_at xstar (α t) htU.1]
            exact mul_one (orientSign xstar)
          exact h'.trans hrhs
        exact h1.trans (congrArg (h_fn (α t) • ·) h2)
      rw [hderiv_eq, hchain, hV_at, hsm1]
      have hsq : orientSign xstar * orientSign xstar = 1 := by
        rcases hsign_eq xstar with h | h <;> rw [h] <;> norm_num
      nlinarith
    obtain ⟨c, hc_pos, t₁, ht₁⟩ := hpos_d
    have ht_diff : ∀ t ≥ t₁, DifferentiableAt ℝ (ch ∘ α) t := fun t ht ↦
      mdifferentiableAt_iff_differentiableAt.mp
        ((mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ)) (chart_mem_atlas ℝ xstar) (ht₁ t ht).1).comp t
          (hα_smooth.mdifferentiable (by simp) t))
    have hlin : ∀ t ≥ t₁,
        orientSign xstar * ch (α t) ≥ orientSign xstar * ch (α t₁) + c * (t - t₁) := by
      intro t ht
      have hmv := Convex.mul_sub_le_image_sub_of_le_deriv
        (D := Ici t₁) (C := c)
        (f := fun s ↦ orientSign xstar * ch (α s))
        (convex_Ici t₁)
        (fun s hs ↦ ((ht_diff s hs).const_mul (orientSign xstar)).continuousAt.continuousWithinAt)
        (fun s hs ↦ ((ht_diff s (interior_subset hs)).const_mul (orientSign xstar)).differentiableWithinAt)
        (fun s hs ↦ by
          have hs_ge : t₁ ≤ s := interior_subset hs
          have h := (ht₁ s hs_ge).2
          have hderiv_mul : deriv (fun u ↦ orientSign xstar * ch (α u)) s =
              orientSign xstar * deriv (ch ∘ α) s := by
            have hd := ((ht_diff s hs_ge).hasDerivAt.const_mul (orientSign xstar)).deriv
            simpa only [Function.comp_apply] using hd
          rw [hderiv_mul]
          exact h)
        t₁ (show t₁ ∈ Ici t₁ from le_rfl) t (show t ∈ Ici t₁ from ht) ht
      linarith
    have hlim_c : Tendsto (fun t ↦ orientSign xstar * ch (α t)) atTop (𝓝 (orientSign xstar * ch xstar)) :=
      tendsto_const_nhds.mul hch_tend
    obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp (hlim_c.eventually (Iio_mem_nhds (by linarith : orientSign xstar * ch xstar < orientSign xstar * ch xstar + 1)))
    let t_big := max t₁ (max t₂ (t₁ + (orientSign xstar * ch xstar + 1 - orientSign xstar * ch (α t₁)) / c + 1))
    have h1 := ht₂ t_big (le_trans (le_max_left _ _) (le_max_right _ _))
    have h2 := hlin t_big (le_max_left _ _)
    have h3 : (orientSign xstar * ch xstar + 1 - orientSign xstar * ch (α t₁)) / c < t_big - t₁ := by
      have : t₁ + (orientSign xstar * ch xstar + 1 - orientSign xstar * ch (α t₁)) / c + 1 ≤ t_big :=
        le_trans (le_max_right t₂ _) (le_max_right t₁ _)
      linarith
    have := mul_lt_mul_of_pos_left h3 hc_pos
    rw [mul_div_cancel₀ _ hc_pos.ne'] at this
    linarith
  obtain ⟨t_T, ht_T_nn, hβ_T_ge⟩ := hβ_unb
  obtain ⟨L, hL_Icc, hβ_L⟩ := intermediate_value_Icc ht_T_nn (hβ_cont.mono (Icc_subset_Ici_self))
    ⟨by linarith [hβ_0], hβ_T_ge⟩
  have hL_pos : 0 < L := lt_of_le_of_ne hL_Icc.1 fun h0 ↦ by
    rw [← h0, hβ_0] at hβ_L; linarith
  have hαL : α L = x₀ := by
    have h1 : hc.symm (α L) = ((0 : ℝ) : AddCircle T) := by
      have h' : (β L : AddCircle T) = hc.symm (α L) := hβ_eq L hL_Icc.1
      rw [← h', hβ_L]
      exact QuotientAddGroup.eq_iff_sub_mem.mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)
    apply hc.symm.injective
    rw [h1]
    exact hα0_eq.trans (by rw [show α 0 = x₀ from Φ.map_zero_apply x₀])
  have hα_per : Periodic α L := fun t ↦ by
    change Φ (t + L) x₀ = Φ t x₀
    rw [Φ.map_add, show Φ L x₀ = x₀ from hαL]
  have hα_inj : InjOn α (Ioc 0 L) := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    have h1 : (β t₁ : AddCircle T) = (β t₂ : AddCircle T) := by
      have e₁ : (β t₁ : AddCircle T) = hc.symm (α t₁) := hβ_eq t₁ ht₁.1.le
      have e₂ : (β t₂ : AddCircle T) = hc.symm (α t₂) := hβ_eq t₂ ht₂.1.le
      rw [e₁, e₂, hEq]
    have hsub := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_iff_sub_mem (N := AddSubgroup.zmultiples T)).mp h1)
    obtain ⟨k, hk⟩ := hsub
    have h0_lt₁ : 0 < β t₁ := by rw [← hβ_0]; exact hβ_strict (by simp) ht₁.1.le ht₁.1
    have h0_lt₂ : 0 < β t₂ := by rw [← hβ_0]; exact hβ_strict (by simp) ht₂.1.le ht₂.1
    have hle₁ : β t₁ ≤ T := by rw [← hβ_L]; exact hβ_strict.monotoneOn ht₁.1.le hL_Icc.1 ht₁.2
    have hle₂ : β t₂ ≤ T := by rw [← hβ_L]; exact hβ_strict.monotoneOn ht₂.1.le hL_Icc.1 ht₂.2
    have hkz : k = 0 := by
      rw [zsmul_eq_mul] at hk
      have hb : |β t₁ - β t₂| < T := by rw [abs_lt]; constructor <;> linarith
      have habs : |(k : ℝ)| * T < T := by simpa [← hk, abs_mul, abs_of_pos hT] using hb
      have h1' : (|k| : ℝ) < 1 := by exact_mod_cast (by nlinarith : |(k : ℝ)| < 1)
      have h2' : |k| < 1 := by exact_mod_cast h1'
      exact abs_lt.mp h2' |> fun ⟨a, b⟩ ↦ by omega
    rw [hkz, zero_zsmul] at hk
    exact hβ_strict.injOn ht₁.1.le ht₂.1.le (sub_eq_zero.mp hk.symm)
  have hα_surj : α '' Ioc 0 L = univ := by
    ext x
    simp only [mem_univ, iff_true]
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (hc.symm x)
    let k : ℤ := ⌈s / T⌉ - 1
    let s' : ℝ := s - k * T
    have hs'_mem : s' ∈ Ioc 0 T := by
      have h1 : s / T ≤ ⌈s / T⌉ := Int.le_ceil _
      have h2 : (⌈s / T⌉ : ℝ) - 1 < s / T := by linarith [Int.ceil_lt_add_one (s / T)]
      have hk : (k : ℝ) = (⌈s / T⌉ : ℝ) - 1 := by simp [k]
      dsimp [s']; rw [hk]; constructor
      · have := mul_lt_mul_of_pos_right h2 hT; rw [div_mul_cancel₀ s hT.ne'] at this; linarith
      · have := mul_le_mul_of_nonneg_right h1 hT.le; rw [div_mul_cancel₀ s hT.ne'] at this; linarith
    have hs'_range : s' ∈ Icc (β 0) (β L) := by
      rw [hβ_0, hβ_L]
      exact ⟨hs'_mem.1.le, hs'_mem.2⟩
    obtain ⟨t, ht_Icc, hβ_t⟩ := intermediate_value_Icc hL_pos.le (hβ_cont.mono Icc_subset_Ici_self) hs'_range
    have ht_pos : 0 < t := lt_of_le_of_ne ht_Icc.1 fun h0 ↦ by
      rw [← h0, hβ_0] at hβ_t; linarith [hs'_mem.1]
    refine ⟨t, ⟨ht_pos, ht_Icc.2⟩, ?_⟩
    have hAC_eq : (s' : AddCircle T) = hc.symm x := by
      rw [← hs]
      exact QuotientAddGroup.eq_iff_sub_mem.mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, by dsimp [s']; rw [zsmul_eq_mul]; push_cast; ring⟩)
    apply hc.symm.injective
    have e : (β t : AddCircle T) = hc.symm (α t) := hβ_eq t ht_Icc.1
    calc hc.symm (α t) = (β t : AddCircle T) := e.symm
      _ = (s' : AddCircle T) := by rw [hβ_t]
      _ = hc.symm x := hAC_eq
  let sc : ℝ := L / (2 * Real.pi)
  have hsc_pos : 0 < sc := by positivity
  let γ : ℝ → C := fun θ ↦ α (sc * θ)
  refine ⟨γ, hα_smooth.comp (contMDiff_const.mul contMDiff_id), ?_, ?_, ?_, ?_⟩
  · intro θ
    change α (sc * (θ + 2 * Real.pi)) = α (sc * θ)
    have : sc * (θ + 2 * Real.pi) = sc * θ + L := by dsimp [sc]; field_simp [Real.pi_ne_zero]
    rw [this, hα_per (sc * θ)]
  · intro θ hz
    have hcomp : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ θ : ℝ →L[ℝ] ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α (sc * θ) : ℝ →L[ℝ] ℝ).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ sc * t) θ : ℝ →L[ℝ] ℝ) :=
      mfderiv_comp θ (hα_smooth.mdifferentiable (by simp) (sc * θ))
        (((hasDerivAt_id θ).const_mul sc).differentiableAt.mdifferentiableAt)
    apply hα_imm (sc * θ)
    apply ContinuousLinearMap.ext
    intro (v : ℝ)
    have h1 := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M ((sc⁻¹ * v : ℝ))) hz
    rw [hcomp] at h1
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α (sc * θ) : ℝ →L[ℝ] ℝ)
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ sc * t) θ : ℝ →L[ℝ] ℝ) (sc⁻¹ * v)) = 0 at h1
    have hmul : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ sc * t) θ : ℝ →L[ℝ] ℝ) (sc⁻¹ * v) = v := by
      have hd : HasDerivAt (fun t : ℝ ↦ sc * t) sc θ := by simpa using (hasDerivAt_id θ).const_mul sc
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ sc * t) θ :=
        hd.differentiableAt.mdifferentiableAt
      have hmf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ sc * t) θ : ℝ →L[ℝ] ℝ) =
          fderiv ℝ (fun t : ℝ ↦ sc * t) θ := by
        ext; simp [mfderiv, hmd, writtenInExtChartAt, fderivWithin_univ, tangentSpaceCastModel]; rfl
      rw [hmf, hd.hasFDerivAt.fderiv]
      change (sc⁻¹ * v) * sc = v
      field_simp [hsc_pos.ne']
    rwa [hmul] at h1
  · intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have h1 : sc * θ₁ ∈ Ioc 0 L := ⟨mul_pos hsc_pos hθ₁.1, by
      calc sc * θ₁ ≤ sc * (2 * Real.pi) := mul_le_mul_of_nonneg_left hθ₁.2 hsc_pos.le
        _ = L := by dsimp [sc]; field_simp [Real.pi_ne_zero]⟩
    have h2 : sc * θ₂ ∈ Ioc 0 L := ⟨mul_pos hsc_pos hθ₂.1, by
      calc sc * θ₂ ≤ sc * (2 * Real.pi) := mul_le_mul_of_nonneg_left hθ₂.2 hsc_pos.le
        _ = L := by dsimp [sc]; field_simp [Real.pi_ne_zero]⟩
    exact mul_left_cancel₀ hsc_pos.ne' (hα_inj h1 h2 hEq)
  · ext x
    simp only [mem_univ, iff_true]
    obtain ⟨t, ht, rfl⟩ : x ∈ α '' Ioc 0 L := by rw [hα_surj]; trivial
    refine ⟨sc⁻¹ * t, ⟨mul_pos (inv_pos.mpr hsc_pos) ht.1, ?_⟩, ?_⟩
    · have : sc * (2 * Real.pi) = L := by dsimp [sc]; field_simp [Real.pi_ne_zero]
      rw [inv_mul_le_iff₀ hsc_pos, this]; exact ht.2
    · change α (sc * (sc⁻¹ * t)) = α t; rw [mul_inv_cancel_left₀ hsc_pos.ne']

/-- Thin wrapper to equip a 1D manifold modeled on `Fin 1 → ℝ` with a single unambiguous
`ChartedSpace ℝ` instance (zero typeclass diamonds). -/
@[ext]
private structure Real1D (L₀ : Type*) where
  val : L₀

private instance instTopologicalSpaceReal1D {L₀ : Type*} [TopologicalSpace L₀] :
    TopologicalSpace (Real1D L₀) :=
  TopologicalSpace.induced Real1D.val inferInstance

private lemma continuous_Real1D_val {L₀ : Type*} [TopologicalSpace L₀] :
    Continuous (Real1D.val : Real1D L₀ → L₀) :=
  continuous_induced_dom

private lemma continuous_Real1D_mk {L₀ : Type*} [TopologicalSpace L₀] :
    Continuous (Real1D.mk : L₀ → Real1D L₀) :=
  continuous_induced_rng.mpr continuous_id

private def homeomorphReal1D {L₀ : Type*} [TopologicalSpace L₀] : Real1D L₀ ≃ₜ L₀ where
  toFun := Real1D.val
  invFun := Real1D.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_Real1D_val
  continuous_invFun := continuous_Real1D_mk

private instance instT2SpaceReal1D {L₀ : Type*} [TopologicalSpace L₀] [T2Space L₀] :
    T2Space (Real1D L₀) :=
  homeomorphReal1D.symm.t2Space

private instance instCompactSpaceReal1D {L₀ : Type*} [TopologicalSpace L₀] [CompactSpace L₀] :
    CompactSpace (Real1D L₀) :=
  homeomorphReal1D.symm.compactSpace

/-- Every compact Hausdorff smooth 1-manifold `L₀` (modeled on `Fin 1 → ℝ`) has finitely many
connected components, each parametrized by a smooth `2π`-periodic immersion `γ c : ℝ → L₀` that is
bijective on `Ioc 0 (2 * π)` onto its component `ConnectedComponents.mk ⁻¹' {c}`. -/
public theorem exists_smooth_periodic_immersions_of_compact_1d
    {L₀ : Type*} [TopologicalSpace L₀] [T2Space L₀] [CompactSpace L₀]
    [ChartedSpace (Fin 1 → ℝ) L₀] [IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ L₀] :
    Finite (ConnectedComponents L₀) ∧
    ∃ γ : ConnectedComponents L₀ → ℝ → L₀,
      ∀ c : ConnectedComponents L₀,
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ (γ c) ∧
        Function.Periodic (γ c) (2 * Real.pi) ∧
        (∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℝ) (γ c) θ ≠ 0) ∧
        InjOn (γ c) (Ioc 0 (2 * Real.pi)) ∧
        γ c '' Ioc 0 (2 * Real.pi) = ConnectedComponents.mk ⁻¹' {c} := by
  obtain ⟨hfin, path, T, hpath⟩ := exists_periodic_traces_of_compact_smooth_1d (L₀ := L₀)
  refine ⟨hfin, ?_⟩
  let e1 : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let : ChartedSpace ℝ (Real1D L₀) :=
    { atlas := {f | ∃ g ∈ ChartedSpace.atlas (H := Fin 1 → ℝ) (M := L₀),
        f = homeomorphReal1D.toOpenPartialHomeomorph.trans
          (g.trans e1.toHomeomorph.toOpenPartialHomeomorph)}
      chartAt := fun x ↦
        homeomorphReal1D.toOpenPartialHomeomorph.trans
          ((chartAt (Fin 1 → ℝ) x.val).trans e1.toHomeomorph.toOpenPartialHomeomorph)
      mem_chart_source := fun x ↦ by simp [homeomorphReal1D, mem_chart_source]
      chart_mem_atlas := fun x ↦ ⟨chartAt (Fin 1 → ℝ) x.val, chart_mem_atlas (Fin 1 → ℝ) x.val, rfl⟩ }
  have hM_real : IsManifold 𝓘(ℝ, ℝ) ∞ (Real1D L₀) := by
    apply isManifold_of_contDiffOn
    intro f f' hf hf'
    obtain ⟨g, hg, rfl⟩ := hf
    obtain ⟨g', hg', rfl⟩ := hf'
    have hcomp := (contDiffGroupoid ∞ 𝓘(ℝ, Fin 1 → ℝ)).compatible hg hg'
    have hcd : ContDiffOn ℝ ∞ (g.symm ≫ₕ g') (g.symm ≫ₕ g').source := by
      simpa [contDiffPregroupoid] using hcomp.1
    have hfn : ((homeomorphReal1D.toOpenPartialHomeomorph.trans
        (g.trans e1.toHomeomorph.toOpenPartialHomeomorph)).symm ≫ₕ
        (homeomorphReal1D.toOpenPartialHomeomorph.trans
        (g'.trans e1.toHomeomorph.toOpenPartialHomeomorph)) : ℝ → ℝ) =
        e1 ∘ (g.symm ≫ₕ g') ∘ e1.symm := by
      ext x; simp [homeomorphReal1D]
    rw [hfn]
    refine e1.contDiff.comp_contDiffOn (hcd.comp e1.symm.contDiff.contDiffOn ?_)
    intro x hx
    simpa [OpenPartialHomeomorph.trans_assoc] using hx
  -- `Real1D.val : Real1D L₀ → L₀` is a smooth diffeomorphism (in fact `e1.symm` in charts).
  have hsm_val : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ (Real1D.val : Real1D L₀ → L₀) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨continuous_Real1D_val.continuousAt, ?_⟩
    let ch := chartAt (Fin 1 → ℝ) x.val
    have heq : (extChartAt 𝓘(ℝ, Fin 1 → ℝ) x.val ∘ (Real1D.val : Real1D L₀ → L₀) ∘
        (extChartAt 𝓘(ℝ, ℝ) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℝ) x x)] e1.symm := by
      filter_upwards [(ch.open_target.preimage e1.symm.continuous).mem_nhds (by
        change e1.symm (e1 (ch x.val)) ∈ ch.target
        rw [e1.symm_apply_apply]
        exact mem_chart_target (Fin 1 → ℝ) x.val)] with u hu
      change ch (ch.symm (e1.symm u)) = e1.symm u
      exact ch.right_inv hu
    exact e1.symm.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) (by
        change ch (ch.symm (e1.symm (e1 (ch x.val)))) = e1.symm (e1 (ch x.val))
        rw [e1.symm_apply_apply, ch.right_inv (mem_chart_target (Fin 1 → ℝ) x.val)])
  have hsm_mk : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ) ∞ (Real1D.mk : L₀ → Real1D L₀) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨continuous_Real1D_mk.continuousAt, ?_⟩
    let ch := chartAt (Fin 1 → ℝ) x
    have heq : (extChartAt 𝓘(ℝ, ℝ) (Real1D.mk x) ∘ (Real1D.mk : L₀ → Real1D L₀) ∘
        (extChartAt 𝓘(ℝ, Fin 1 → ℝ) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Fin 1 → ℝ) x x)] e1 := by
      filter_upwards [ch.open_target.mem_nhds (mem_chart_target (Fin 1 → ℝ) x)] with u hu
      change e1 (ch (ch.symm u)) = e1 u
      exact congrArg e1 (ch.right_inv hu)
    exact e1.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) (by
        change e1 (ch (ch.symm (ch x))) = e1 (ch x)
        rw [ch.right_inv (mem_chart_target (Fin 1 → ℝ) x)])
  have hper_comp : ∀ c : ConnectedComponents L₀, ∃ γ_c : ℝ → L₀,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ γ_c ∧
      Function.Periodic γ_c (2 * Real.pi) ∧
      (∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℝ) γ_c θ ≠ 0) ∧
      InjOn γ_c (Ioc 0 (2 * Real.pi)) ∧
      γ_c '' Ioc 0 (2 * Real.pi) = ConnectedComponents.mk ⁻¹' {c} := by
    intro c
    obtain ⟨hTc, hpc_cont, hpc_per, hpc_inj, hpc_img⟩ := hpath c
    have hcomp_closed_all : ∀ c' : ConnectedComponents L₀,
        IsClosed (ConnectedComponents.mk ⁻¹' ({c'} : Set (ConnectedComponents L₀))) := by
      intro c'
      obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep c'
      have heq : ConnectedComponents.mk ⁻¹' ({c'} : Set (ConnectedComponents L₀)) =
          connectedComponent x₀ := by
        rw [← hx₀]
        ext x
        simp only [Set.mem_preimage]
        exact ⟨fun h ↦ (Quotient.exact h) ▸ mem_connectedComponent,
          fun h ↦ Quotient.sound (connectedComponent_eq h).symm⟩
      rw [heq]
      exact isClosed_connectedComponent
    have hcomp_closed : IsClosed (ConnectedComponents.mk ⁻¹' ({c} : Set (ConnectedComponents L₀))) :=
      hcomp_closed_all c
    have hcomp_open : IsOpen (ConnectedComponents.mk ⁻¹' ({c} : Set (ConnectedComponents L₀))) := by
      have : Finite (ConnectedComponents L₀) := hfin
      have hcompl : (ConnectedComponents.mk ⁻¹' ({c} : Set (ConnectedComponents L₀)))ᶜ =
          ⋃ c' ≠ c, ConnectedComponents.mk ⁻¹' ({c'} : Set (ConnectedComponents L₀)) := by
        ext x; simp
      rw [← isClosed_compl_iff, hcompl]
      exact isClosed_iUnion_of_finite fun c' ↦ isClosed_iUnion_of_finite fun _ ↦ hcomp_closed_all c'
    let O : TopologicalSpace.Opens (Real1D L₀) :=
      ⟨Real1D.val ⁻¹' (ConnectedComponents.mk ⁻¹' {c}), hcomp_open.preimage continuous_Real1D_val⟩
    have hO_closed : IsClosed (O : Set (Real1D L₀)) :=
      hcomp_closed.preimage continuous_Real1D_val
    have : CompactSpace O := isCompact_iff_compactSpace.mp hO_closed.isCompact
    have : T2Space O := inferInstance
    let : ChartedSpace ℝ O := inferInstance
    have : IsManifold 𝓘(ℝ, ℝ) ∞ O := inferInstance
    let pO : ℝ → O := fun t ↦ ⟨Real1D.mk (path c t), by
      have hmem : path c t ∈ path c '' Ioc 0 (T c) := by
        let k : ℤ := ⌈t / T c⌉ - 1
        let t' : ℝ := t - k * T c
        have ht'_mem : t' ∈ Ioc 0 (T c) := by
          have h1 : t / T c ≤ ⌈t / T c⌉ := Int.le_ceil _
          have h2 : (⌈t / T c⌉ : ℝ) - 1 < t / T c := by linarith [Int.ceil_lt_add_one (t / T c)]
          have hk : (k : ℝ) = (⌈t / T c⌉ : ℝ) - 1 := by simp [k]
          dsimp [t']; rw [hk]; constructor
          · have := mul_lt_mul_of_pos_right h2 hTc; rw [div_mul_cancel₀ t hTc.ne'] at this; linarith
          · have := mul_le_mul_of_nonneg_right h1 hTc.le; rw [div_mul_cancel₀ t hTc.ne'] at this; linarith
        refine ⟨t', ht'_mem, ?_⟩
        have ht_eq : t = t' + k • T c := by dsimp [t']; rw [zsmul_eq_mul]; ring
        rw [ht_eq, hpc_per.zsmul k t']
      rwa [hpc_img] at hmem⟩
    have hpO_cont : Continuous pO := (continuous_Real1D_mk.comp hpc_cont).subtype_mk _
    have hpO_per : Function.Periodic pO (T c) := fun t ↦ Subtype.ext (congrArg Real1D.mk (hpc_per t))
    have hpO_inj : InjOn pO (Ioc 0 (T c)) := fun t₁ ht₁ t₂ ht₂ hEq ↦
      hpc_inj ht₁ ht₂ (congrArg (fun z ↦ z.1.val) hEq)
    have hpO_surj : pO '' Ioc 0 (T c) = univ := by
      ext ⟨⟨x⟩, hx⟩
      simp only [mem_univ, iff_true]
      obtain ⟨t, ht, htx⟩ : x ∈ path c '' Ioc 0 (T c) := by rwa [hpc_img]
      exact ⟨t, ht, Subtype.ext (congrArg Real1D.mk htx)⟩
    obtain ⟨γO, hγO_sm, hγO_per, hγO_imm, hγO_inj, hγO_surj⟩ :=
      exists_smooth_periodic_immersion_of_connected_1d hTc hpO_cont hpO_per hpO_inj hpO_surj
    refine ⟨fun θ ↦ (γO θ).1.val, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsm_val.comp (contMDiff_subtype_val.comp hγO_sm)
    · intro θ; exact congrArg (fun z ↦ z.1.val) (hγO_per θ)
    · intro θ hz
      apply hγO_imm θ
      classical
      let invO : L₀ → O := fun x ↦ if hx : Real1D.mk x ∈ O then ⟨Real1D.mk x, hx⟩ else γO θ
      have hinv_sub : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun y : Real1D L₀ ↦ if hy : y ∈ O then (⟨y, hy⟩ : O) else γO θ) (γO θ).1 := by
        have hc : ContinuousAt (fun y : Real1D L₀ ↦ if hy : y ∈ O then (⟨y, hy⟩ : O) else γO θ) (γO θ).1 := by
          change Filter.Tendsto (fun y : Real1D L₀ ↦ if hy : y ∈ O then (⟨y, hy⟩ : O) else γO θ)
            (𝓝 (γO θ).1) (𝓝 (if hy : (γO θ).1 ∈ O then ⟨(γO θ).1, hy⟩ else γO θ))
          rw [dite_eq_left (γO θ).2, tendsto_subtype_rng]
          refine Filter.Tendsto.congr' ?_ tendsto_id
          filter_upwards [O.isOpen.mem_nhds (γO θ).2] with y hy
          have hmem : y ∈ O := hy
          simp only [id_eq, dite_eq_left hmem]
        rw [contMDiffAt_iff]
        refine ⟨hc, ?_⟩
        have heq : (extChartAt 𝓘(ℝ, ℝ) (γO θ) ∘
            (fun y : Real1D L₀ ↦ if hy : y ∈ O then (⟨y, hy⟩ : O) else γO θ) ∘
            (extChartAt 𝓘(ℝ, ℝ) (γO θ).1).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℝ) (γO θ).1 (γO θ).1)] id := by
          have hx_mem : (extChartAt 𝓘(ℝ, ℝ) (γO θ).1).symm (extChartAt 𝓘(ℝ, ℝ) (γO θ).1 (γO θ).1) ∈ O := by
            rw [(extChartAt 𝓘(ℝ, ℝ) (γO θ).1).left_inv (mem_extChartAt_source (γO θ).1)]
            exact (γO θ).2
          filter_upwards [(extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℝ)) (γO θ).1),
            ((continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℝ)) (γO θ).1).eventually
              (O.isOpen.mem_nhds hx_mem))] with u hu huO
          have hmem : (extChartAt 𝓘(ℝ, ℝ) (γO θ).1).symm u ∈ O := huO
          dsimp only [Function.comp_apply, id_eq]
          rw [dite_eq_left hmem]
          change (extChartAt 𝓘(ℝ, ℝ) (γO θ)) (⟨(extChartAt 𝓘(ℝ, ℝ) (γO θ).1).symm u, hmem⟩) = u
          exact (extChartAt 𝓘(ℝ, ℝ) (γO θ).1).right_inv hu
        have hself : (if hy : (γO θ).1 ∈ O then (⟨(γO θ).1, hy⟩ : O) else γO θ) = γO θ := by
          rw [dite_eq_left (γO θ).2]
        rw [hself]
        exact contDiffAt_id.contDiffWithinAt.congr_of_eventuallyEq
          (heq.filter_mono nhdsWithin_le_nhds) (by
            have hx_mem : (extChartAt 𝓘(ℝ, ℝ) (γO θ).1).symm (extChartAt 𝓘(ℝ, ℝ) (γO θ).1 (γO θ).1) ∈ O := by
              rw [(extChartAt 𝓘(ℝ, ℝ) (γO θ).1).left_inv (mem_extChartAt_source (γO θ).1)]
              exact (γO θ).2
            dsimp only [Function.comp_apply, id_eq]
            rw [dite_eq_left hx_mem]
            change (extChartAt 𝓘(ℝ, ℝ) (γO θ))
              (⟨(extChartAt 𝓘(ℝ, ℝ) (γO θ).1).symm (extChartAt 𝓘(ℝ, ℝ) (γO θ).1 (γO θ).1), hx_mem⟩) =
              extChartAt 𝓘(ℝ, ℝ) (γO θ).1 (γO θ).1
            exact (extChartAt 𝓘(ℝ, ℝ) (γO θ).1).right_inv (mem_extChartAt_target (γO θ).1))
      have hinv : ContMDiffAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ) ∞ invO (γO θ).1.val :=
        hinv_sub.comp (γO θ).1.val (hsm_mk (γO θ).1.val)
      have hev : (invO ∘ Real1D.val ∘ Subtype.val ∘ γO) = γO := by
        ext θ'; simp [invO, (γO θ').2]
      have hchain := mfderiv_comp θ (hinv.mdifferentiableAt (by simp))
        ((hsm_val.comp (contMDiff_subtype_val.comp hγO_sm)).mdifferentiableAt (by simp))
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (invO ∘ Real1D.val ∘ Subtype.val ∘ γO) θ =
        (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ) invO ((γO θ).1.val)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℝ) (fun θ' ↦ (γO θ').1.val) θ) at hchain
      rw [hev, hz, ContinuousLinearMap.comp_zero] at hchain
      exact hchain
    · intro θ₁ hθ₁ θ₂ hθ₂ hEq
      exact hγO_inj hθ₁ hθ₂ (Subtype.ext (Real1D.ext hEq))
    · ext x; constructor
      · rintro ⟨θ, _, rfl⟩; exact (γO θ).2
      · intro hx
        obtain ⟨θ, hθ, hEq⟩ : (⟨Real1D.mk x, hx⟩ : O) ∈ γO '' Ioc 0 (2 * Real.pi) := by
          rw [hγO_surj]; trivial
        exact ⟨θ, hθ, congrArg (fun z ↦ z.1.val) hEq⟩
  choose γ hγ using hper_comp
  exact ⟨γ, hγ⟩

end SmoothPeriodic1D

end LeanGeometry.Ilmanen1995
