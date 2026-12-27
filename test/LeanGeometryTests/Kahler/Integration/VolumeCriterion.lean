module

public import LeanGeometry.KahlerRicciFlow.CalabiYau

/-! The uniform bound in Proposition 6.4 concerns a given long-time solution. -/

open KAWA
open scoped Manifold ContDiff

universe u

/-- Choose one positive bound for all nonnegative times. Use the integral of the
top exterior power and the real de Rham image of the initial Chern class. -/
public abbrev KahlerIntegration.UniformVolumeCriterion : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)},
    IsKahlerRicciFlowOn w₀ w ⊤ → ∀ h₀ : IsKahler w₀,
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → topPowerIntegral h₀ (w t) ≤ C) ↔
        h11ToDeRham n X (firstChernClass w₀ h₀) = 0
