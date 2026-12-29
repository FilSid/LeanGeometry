module

import LeanGeometry.Analysis.QuadraticMinimum
import Mathlib.Util.AssertNoSorry

open LeanGeometry
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {u r : X → ℝ}

example
    (hu : Continuous u) (hr : Continuous r) (hr₀ : ∀ x, 0 ≤ r x)
    (hK : ∀ b, IsCompact {x | r x ≤ b}) (hneg : ∃ x, u x < 0)
    (hmin : ∀ x, u x < 0 → ¬ IsLocalMin u x) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x,
      R < r x ∧ 0 < 1 - t * r x ∧ u x < 0 ∧ δ ≤ (1 - t * r x) ^ 2 * (-u x) ∧
      IsMaxOn (fun y ↦ (1 - t * r y) ^ 2 * (-u y)) {y | t * r y ≤ 1} x :=
  exists_quadratic_cutoff_max_of_not_isLocalMin hu hr hr₀ hK hneg hmin R

example {t : ℝ} (ht : 0 ≤ t) {x : X}
    (hx : 0 < 1 - t * r x) (hn : u x < 0)
    (hmax : IsMaxOn (fun y ↦ (1 - t * r y) ^ 2 * (-u y)) {y | t * r y ≤ 1} x)
    {ρ : X → ℝ} (hc : ContinuousAt ρ x) (he : ρ x = r x)
    (hs : ∀ᶠ y in 𝓝 x, r y ≤ ρ y) :
    IsLocalMin (fun y ↦ u y + ((1 - t * r x) ^ 2 * (-u x)) / (1 - t * ρ y) ^ 2) x :=
  isLocalMin_add_div_sq_of_cutoff_max ht hx hn hmax hc he hs

assert_no_sorry LeanGeometry.exists_quadratic_cutoff_max_of_not_isLocalMin
assert_no_sorry LeanGeometry.isLocalMin_add_div_sq_of_cutoff_max
