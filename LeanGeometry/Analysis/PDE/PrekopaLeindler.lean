/-
Adapted by LeanGeometry from the statements and conventions of EllipticRegularityLean
by Scott Armstrong, Tuomo Kuusi and Amélie Loher, Apache-2.0.
Source 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. See docs/elliptic-integration.md
for the original paths, proof changes and compatibility limits.
-/
module

public import LeanGeometry.Analysis.PDE.Coordinates
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Real
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Prékopa–Leindler in native coordinates

Recover the measurable-function and volume interfaces used by the earlier
EllipticRegularityLean proof, PDEFoundation/FunctionalInequalities/PrekopaLeindler
at 1e29da02. Tau Ceti assigns its parameter to the second input.
-/

public section

namespace PDE.PrekopaLeindlerProof

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

theorem volume_add_compact {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hKne : K.Nonempty) (hLne : L.Nonempty) :
    volume K + volume L ≤ volume (K + L) :=
  TauCeti.Real.volume_add_volume_le_of_isCompact hKne hK hLne hL

theorem volume_add_measurable {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) :=
  TauCeti.Real.volume_add_volume_le hAne hA hBne hB

theorem volume_smul_add_smul {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ENNReal.ofReal l * volume A + ENNReal.ofReal (1 - l) * volume B ≤
      volume (l • A + (1 - l) • B) := by
  have _ := And.intro hA (And.intro hl0 hl1)
  exact TauCeti.Real.mul_volume_add_mul_volume_le hAne hBne hB.nullMeasurableSet

theorem lintegral_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
  simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hf.aemeasurable one_pos

theorem lintegral_eq_lintegral_volume_lt {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ t in Ioi (0 : ℝ), volume {x | ENNReal.ofReal t < f x} :=
  lintegral_eq_lintegral_meas_lt hf

theorem lintegral_Ioi_indicator_lt (c : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < c}.indicator 1 t = c := by
  have h := lintegral_eq_lintegral_meas_lt (μ := Measure.dirac ())
    (f := fun _ : Unit => c) measurable_const
  rw [lintegral_dirac] at h
  refine (lintegral_congr_ae ?_).trans h.symm
  exact ae_of_all _ fun t => by by_cases h : ENNReal.ofReal t < c <;> simp [h]

theorem measurable_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞) :
    Measurable fun t : ℝ => μ {x | ENNReal.ofReal t < f x} :=
  Antitone.measurable fun _ _ h =>
    measure_mono fun _ hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hx

theorem rpow_mul_rpow_le {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (u v : ℝ≥0∞) :
    u ^ l * v ^ (1 - l) ≤ ENNReal.ofReal l * u + ENNReal.ofReal (1 - l) * v := by
  simpa only [sub_sub_cancel] using ENNReal.geom_mean_le_arith_mean2_weighted_ofReal
    (sub_nonneg.mpr hl1.le) (sub_le_self 1 hl0.le) u v

private theorem min_le_geometric {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (u v : ℝ≥0∞) :
    min u v ≤ u ^ l * v ^ (1 - l) := by
  simpa only [sub_sub_cancel] using ENNReal.min_le_rpow_one_sub_mul_rpow u v
    (sub_nonneg.mpr hl1.le) (sub_le_self 1 hl0.le)

theorem superlevel_subset {l : ℝ} {f g k : ℝ → ℝ≥0∞} (hl0 : 0 < l) (hl1 : l < 1) {t : ℝ}
    (ht : 0 < t)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ k (l • x + (1 - l) • y)) :
    l • {x | ENNReal.ofReal t < f x} + (1 - l) • {x | ENNReal.ofReal t < g x} ⊆
      {x | ENNReal.ofReal t < k x} := by
  have _ := ht
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact (lt_min hx hy).trans_le ((min_le_geometric hl0 hl1 _ _).trans (hyp x y))

theorem normalized_oneDim {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {f g k : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfs : ∀ t : ℝ≥0∞, t < 1 → ∃ x, t < f x) (hgs : ∀ t : ℝ≥0∞, t < 1 → ∃ x, t < g x)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ k (l • x + (1 - l) • y)) :
    ENNReal.ofReal l * (∫⁻ x, f x) + ENNReal.ofReal (1 - l) * (∫⁻ x, g x) ≤ ∫⁻ x, k x := by
  have sup (F : ℝ → ℝ≥0∞) (hu : ∀ x, F x ≤ 1) (hs : ∀ t : ℝ≥0∞, t < 1 → ∃ x, t < F x) :
      ⨆ x, F x = 1 := by
    refine le_antisymm (iSup_le hu) (le_of_not_gt fun h => ?_)
    obtain ⟨x, hx⟩ := hs _ h
    exact hx.not_ge (le_iSup F x)
  exact TauCeti.Real.mul_lintegral_add_mul_lintegral_le hf.aemeasurable hg.aemeasurable
    hk.aemeasurable ((sup _ hf1 hfs).trans (sup _ hg1 hgs).symm)
    fun x y => (min_le_geometric hl0 hl1 _ _).trans (hyp x y)

theorem oneDim {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {f g k : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ k (l • x + (1 - l) • y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, k x := by
  have h := TauCeti.Real.hasPrekopaLeindler_volume (sub_nonneg.mpr hl1.le)
    (sub_le_self 1 hl0.le)
  rw [Measure.hasPrekopaLeindler_def, sub_sub_cancel] at h
  exact h hf hg hk hyp

theorem oneDim_bounded {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {f g k : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    {M N : ℝ≥0∞} (hM : M ≠ ∞) (hN : N ≠ ∞) (hfM : ∀ x, f x ≤ M) (hgN : ∀ x, g x ≤ N)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ k (l • x + (1 - l) • y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, k x := by
  have _ := And.intro (And.intro hM hN) (And.intro hfM hgN)
  exact oneDim hl0 hl1 hf hg hk hyp

theorem ennreal_vec (d : ℕ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {f g k : Vec d → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ k (l • x + (1 - l) • y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, k x := by
  have h := TauCeti.hasPrekopaLeindler_volume_pi (Fin d) (sub_nonneg.mpr hl1.le)
    (sub_le_self 1 hl0.le)
  rw [Measure.hasPrekopaLeindler_def, sub_sub_cancel] at h
  exact h hf hg hk hyp

theorem tendsto_lintegral_truncate {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Tendsto (fun n : ℕ => ∫⁻ x, min (f x) n) atTop (𝓝 (∫⁻ x, f x)) := by
  have mono : Monotone (fun (n : ℕ) (x : ℝ) => min (f x) (n : ℝ≥0∞)) :=
    fun _ _ h _ => min_le_min_left _ (Nat.cast_le.mpr h)
  have h := tendsto_atTop_iSup (fun _ _ h => lintegral_mono (mono h) (μ := volume))
  rw [← lintegral_iSup (fun n => hf.min measurable_const) mono] at h
  simpa [← inf_iSup_eq, ENNReal.iSup_natCast] using h

theorem splitting_symm_combo (d : ℕ) (l : ℝ) (p q : ℝ × Vec d) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
        (l • p + (1 - l) • q) =
      l • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p +
        (1 - l) • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm q := by
  funext i
  cases i using Fin.cases <;> simp [MeasurableEquiv.piFinSuccAbove]

end PDE.PrekopaLeindlerProof
