module

public import LeanGeometry.Geometry.Kahler.ConeSublevelCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Compact support on the regular locus

A positive threshold on a continuous defining function excludes the
singular locus, even when the latter is not isolated. The outer
transition controls the ambient support using the potential.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Filter Topology Set Real
open scoped Manifold ContDiff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restrict a proper sublevel to the part where the logarithm of a
defining function is bounded below. -/
theorem isCompact_log_sublevel {i : X → Y} (hi : IsInducing i)
    {F H : Y → ℝ} (hF : ∀ b : ℝ, IsCompact {y | F y ≤ b})
    (hc : Continuous H) (hr : ∀ y, 0 < H y ↔ y ∈ range i)
    {f ℓ : X → ℝ} (hf : ∀ x, F (i x) = f x) (hl : ∀ x, ℓ x = log (H (i x)))
    (b a : ℝ) : IsCompact {x | f x ≤ b ∧ a ≤ ℓ x} := by
  let K := {y | F y ≤ b} ∩ {y | exp a ≤ H y}
  have hk : IsCompact K := (hF b).inter_right (isClosed_le continuous_const hc)
  have hr' : K ⊆ range i := fun y hy ↦ (hr y).mp ((exp_pos a).trans_le hy.2)
  have he : {x | f x ≤ b ∧ a ≤ ℓ x} = i ⁻¹' K := by
    ext x
    change (f x ≤ b ∧ a ≤ ℓ x) ↔ F (i x) ≤ b ∧ exp a ≤ H (i x)
    rw [hf, hl, Real.le_log_iff_exp_le ((hr _).mpr (mem_range_self x))]
  rw [he]
  exact hi.isCompact_preimage' hk hr'

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

/-- Support, range and convergence for the same cutoff sequence. -/
theorem sublevelCutoff_properties [T2Space X] (f ℓ : FunR)
    (hk : ∀ b a : ℝ, IsCompact {x | f x ≤ b ∧ a ≤ ℓ x}) (b : ℝ) :
    let χ := sublevelCutoff f ℓ b
    (∀ j, HasCompactSupport (χ j)) ∧ (∀ j x, χ j x ∈ Icc (0 : ℝ) 1) ∧
    (∀ j x, χ j x ≠ 0 → f x ≤ b + 2) ∧
    (∀ x, f x ≤ b → Tendsto (fun j ↦ χ j x) atTop (𝓝 1)) := by
  intro χ
  have hs (j : ℕ) (x : X) (h : χ j x ≠ 0) : f x ≤ b + 2 ∧ -(j + 1 : ℝ) ≤ ℓ x := by
    rw [show χ = sublevelCutoff f ℓ b from rfl, sublevelCutoff_apply] at h
    have h₁ := left_ne_zero_of_mul h
    have h₂ := right_ne_zero_of_mul h
    rw [Ne, smoothTransition.zero_iff_nonpos, not_le] at h₁ h₂
    have ht : -1 < ℓ x / (j + 1 : ℝ) := by linarith only [h₂]
    rw [lt_div_iff₀ (by positivity), neg_one_mul] at ht
    exact ⟨by linarith only [h₁], ht.le⟩
  refine ⟨fun j ↦ HasCompactSupport.of_support_subset_isCompact (hk (b+2) (-(j+1 : ℝ)))
    (fun x hx ↦ hs j x hx), ?_, fun j x h ↦ (hs j x h).1, ?_⟩
  · intro j x
    rw [show χ = sublevelCutoff f ℓ b from rfl, sublevelCutoff_apply]
    exact ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
        (smoothTransition.le_one _)⟩
  intro x hx
  have ht : Tendsto (fun j : ℕ ↦ (j + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun j : ℕ ↦ 1 + ℓ x / (j + 1 : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := ℓ x)).div_atTop ht)
  simp only [χ, sublevelCutoff_apply, smoothTransition.one_of_one_le
    (show 1 ≤ b + 2 - f x by linarith only [hx]), one_mul]
  simpa only [smoothTransition.one, Function.comp_def] using smoothTransition.continuousAt.tendsto.comp hq

end LeanGeometry.Kahler
