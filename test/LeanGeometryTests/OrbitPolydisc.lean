module

import LeanGeometry.Geometry.Complex.OrbitPolydisc
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Filter Set Metric
open scoped Topology

variable {H : Type*} [Group H] [Fintype H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
assert_no_sorry exists_polydisc_orbit_stabilizer

example (c : E) {U : Set E} (hu : U ∈ 𝓝 c) :
    ∃ R : Fin n → ℝ, (∀ i, 0 < R i) ∧
      univ.pi (fun i ↦ closedBall (c i) (R i)) ⊆ U ∧
      ∀ᶠ z in 𝓝 c, ∀ g : H, ρ g c ≠ c → ∃ i, R i < dist (ρ g z i) (c i) := by
  obtain ⟨R, hr, hsub, he⟩ := exists_polydisc_orbit_stabilizer ρ c hu
  refine ⟨R, hr, hsub, ?_⟩
  filter_upwards [he] with z hz g hg
  have hout : ¬∀ i, dist (ρ g z i) (c i) < R i :=
    fun h ↦ hg ((hz g).2.mp fun i _ ↦ h i)
  obtain ⟨i, hi⟩ := not_forall.mp hout
  exact ⟨i, lt_of_le_of_ne (le_of_not_gt hi) ((hz g).1 i).symm⟩

end LeanGeometry
