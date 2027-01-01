module

import LeanGeometry.Geometry.Complex.OrbitCauchyKernel
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) (w : Fin n → ℂ) (hw : ∀ i, w i ≠ 0) :
    ∃ K : ((H ⊕ H → Option (Fin n)) → ℂ) × (Fin n → ℂ) → ℂ,
      AnalyticAt ℂ K (orbitMoments ρ 0, w) ∧
        K (orbitMoments ρ 0, w) = (Fintype.card H : ℂ) * (∏ i, w i)⁻¹ := by
  obtain ⟨K, hK⟩ := exists_analyticAt_orbitCauchyKernel ρ
  refine ⟨K, ?_⟩
  simpa using hK 0 w (fun g i ↦ by simpa using hw i)

assert_no_sorry exists_analyticAt_orbitCauchyKernel

end LeanGeometry
