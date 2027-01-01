module

import LeanGeometry.Geometry.Complex.HolomorphicPullbackAlgebra
import LeanGeometry.Geometry.Complex.OrbitMoments
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped ContDiff

open scoped Classical

example {H : Type*} [Group H] [Fintype H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) (a : H ⊕ H → Option (Fin n)) :
    let Φ := fun z : (Fin n → ℂ) × ℂ ↦ (orbitMoments ρ z.1, z.2)
    (fun z ↦ orbitMoments ρ z.1 a) ∈ holomorphicPullbackAlgebra Φ ∧
      (fun z ↦ z.2) ∈ holomorphicPullbackAlgebra Φ ∧
      ∃ F : ((H ⊕ H → Option (Fin n)) → ℂ) × ℂ → ℂ,
        ContDiff ℂ ω F ∧ ∀ z, F (Φ z) = orbitMoments ρ z.1 a * z.2 := by
  intro Φ
  have h₁ : (fun z ↦ orbitMoments ρ z.1 a) ∈ holomorphicPullbackAlgebra Φ := by
    apply (mem_holomorphicPullbackAlgebra_iff Φ _).mpr
    exact ⟨fun y ↦ y.1 a, contDiff_pi.mp contDiff_fst a, fun _ ↦ rfl⟩
  have h₂ : (fun z ↦ z.2) ∈ holomorphicPullbackAlgebra Φ :=
    (mem_holomorphicPullbackAlgebra_iff Φ _).mpr ⟨Prod.snd, contDiff_snd, fun _ ↦ rfl⟩
  exact ⟨h₁, h₂, (mem_holomorphicPullbackAlgebra_iff Φ _).mp
    ((holomorphicPullbackAlgebra Φ).mul_mem h₁ h₂)⟩

assert_no_sorry holomorphicPullbackAlgebra
assert_no_sorry mem_holomorphicPullbackAlgebra_iff

end LeanGeometry
