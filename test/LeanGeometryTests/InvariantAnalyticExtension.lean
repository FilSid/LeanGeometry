module

import LeanGeometry.Geometry.Complex.InvariantAnalyticExtension
import LeanGeometry.Geometry.Complex.OrbitAnalyticDescent
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Filter Topology

example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) {c : Fin n → ℂ}
    {h f F : (Fin n → ℂ) → ℂ}
    (hh : ∀ g : H, ρ g c = c → ∀ᶠ y in 𝓝 c, h (ρ g y) = h y)
    (hf : ∀ g : H, ρ g c = c → ∀ᶠ y in 𝓝 c, f (ρ g y) = f y)
    (hF : AnalyticAt ℂ F c) (he : ∀ᶠ y in 𝓝 c, h y ≠ 0 → F y = f y) :
    ∃ L : ((H ⊕ H → Option (Fin n)) → ℂ) → ℂ, AnalyticAt ℂ L (orbitMoments ρ c) ∧
      ∀ᶠ y in 𝓝 c, h y ≠ 0 → L (orbitMoments ρ y) = f y := by
  obtain ⟨G, hG, ha, hi⟩ :=
    exists_analyticAt_invariant_of_eventually_eq_off_zero ρ hh hf hF he
  obtain ⟨L, hL, hl⟩ := exists_analyticAt_comp_orbitMoments ρ hG hi
  refine ⟨L, hL, ?_⟩
  filter_upwards [hl, ha] with y hy hy'
  exact fun hn ↦ hy.trans (hy' hn)

assert_no_sorry exists_analyticAt_invariant_of_eventually_eq_off_zero

end LeanGeometry
