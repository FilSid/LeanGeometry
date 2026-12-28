module

import LeanGeometry.Geometry.Kahler.ProjectionNull
import Mathlib.Util.AssertNoSorry

/-! # Rank loss on an exceptional cylinder -/

open LeanGeometry.Kahler MeasureTheory Set

variable {n : ℕ}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)

example (u : V → W) (s : Set W) (hs : volume {y : V | y ∘ Fin.succ ∈ s} = 0) :
    ∀ᵐ z ∂(volume : Measure V), ContDiffAt ℂ 2 u z → u z ∈ s →
      cofactorVector (LinearMap.toMatrix' (fderiv ℂ u z).toLinearMap) = 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_projection_exceptional u s hs)]
    with z hz
  exact fun hu hm ↦ Classical.byContradiction fun hn ↦ hz ⟨hu, hm, hn⟩

assert_no_sorry LeanGeometry.Kahler.volume_projection_exceptional
