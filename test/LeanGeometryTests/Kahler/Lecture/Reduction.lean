module

public import LeanGeometry.Geometry.Kahler.ComponentPotential

/-! The reusable type demanded of the component reduction in every lecture client. -/

open KAWA
open scoped Manifold ContDiff

universe u

/-- Existence on connected manifolds of a fixed dimension suffices for arbitrary
compact Kähler manifolds of that dimension in the same universe. -/
public abbrev KahlerLecture.ComponentReduction : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w a : ↥(closedForms n X)} [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X],
    (∀ (Y : Type u) [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y]
      [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y],
      ∀ w' a' : ↥(closedForms n Y), IsKahler w' → IsExactForm a' →
        ∃ φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), Y; 𝓘(ℝ, ℝ), ℝ⟯, ddC n Y φ = a') →
    IsKahler w → IsExactForm a →
      ∃ φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯, ddC n X φ = a
