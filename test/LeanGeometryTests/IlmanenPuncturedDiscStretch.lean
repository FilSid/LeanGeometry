module

import LeanGeometry.Ilmanen1995.PuncturedDiscStretch
import Mathlib.Util.AssertNoSorry

/-! # Stretching an end after excision of a closed ball -/

namespace LeanGeometryTests.IlmanenPuncturedDiscStretch

open Set LeanGeometry.Ilmanen1995
open scoped ContDiff

local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

-- Use the radial identity for one chart φ i from unconditional_theorem1_punctureFilling.
-- Recover raw mutually inverse smooth maps on the exact domains for gluing.
example {M E : Type*} [NormedAddCommGroup E] (φ : 𝔻* → M) (ι : M → E) (q : E)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hrR : r < R / 2)
    (hrad : ∀ z : 𝔻*, ‖ι (φ z) - q‖ = R * ‖(z : ℂ)‖) :
    let s := {z : ℂ | r < R * ‖z‖ ∧ ‖z‖ < 1}
    let t := Metric.ball (0 : ℂ) 1 \ {0}
    ∃ f g : ℂ → ℂ, MapsTo f s t ∧ MapsTo g t s ∧ InvOn g f s t ∧
      ContDiffOn ℝ ∞ f s ∧ ContDiffOn ℝ ∞ g t ∧
      (∀ z, 3 / 4 ≤ ‖z‖ → f z = z ∧ g z = z) ∧
      ∀ z : 𝔻*, (z : ℂ) ∈ s ↔ ι (φ z) ∉ Metric.closedBall q r := by
  intro s t
  have hratio : r / R < 1 / 2 := (div_lt_iff₀ hR).mpr (by
    simpa only [one_div, inv_mul_eq_div] using hrR)
  obtain ⟨e, hs, ht, hf, hg, hcollar, _⟩ :=
    exists_puncturedDisc_stretch (div_pos hr hR) hratio
  have hsource : e.source = s := by
    rw [hs]
    ext z
    simp only [s, mem_ofPred_eq, div_lt_iff₀ hR, mul_comm R]
  change e.target = t at ht
  refine ⟨e, e.symm, ?_, ?_, ?_, ?_, ?_, hcollar, ?_⟩
  · exact hsource ▸ ht ▸ e.mapsTo
  · exact hsource ▸ ht ▸ e.mapsTo_symm
  · exact hsource ▸ ht ▸ e.invOn
  · exact hsource ▸ hf
  · exact ht ▸ hg
  · intro z
    have hz : ‖(z : ℂ)‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using z.property.1
    simp only [s, mem_ofPred_eq, hz, and_true, Metric.mem_closedBall, dist_eq_norm,
      hrad, not_le]

assert_no_sorry exists_puncturedDisc_stretch

end LeanGeometryTests.IlmanenPuncturedDiscStretch
