module

import LeanGeometry.Geometry.Complex.OrbitAnalyticDescent
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Filter Topology

example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) (c : Fin n → ℂ)
    (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f c) :
    (∀ g : H, ρ g c = c → ∀ᶠ z in 𝓝 c, f (ρ g z) = f z) ↔
      ∃ F : ((H ⊕ H → Option (Fin n)) → ℂ) → ℂ, AnalyticAt ℂ F (orbitMoments ρ c) ∧
        ∀ᶠ z in 𝓝 c, F (orbitMoments ρ z) = f z := by
  refine ⟨exists_analyticAt_comp_orbitMoments ρ hf, ?_⟩
  rintro ⟨F, -, he⟩ g hg
  have ht : Tendsto (ρ g) (𝓝 c) (𝓝 c) := by
    simpa only [hg] using ((ρ g).continuous.tendsto c)
  filter_upwards [he, ht.eventually he] with z hz hgz
  rw [← hgz, ← hz, ((orbitMoments_eq_iff ρ z _).mpr ⟨g, rfl⟩).symm]

assert_no_sorry exists_analyticAt_comp_orbitMoments

end LeanGeometry
