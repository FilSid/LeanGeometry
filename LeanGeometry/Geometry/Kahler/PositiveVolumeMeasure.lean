module

public import LeanGeometry.Bridges.Kahler.VolumeRatio

/-! # Positivity and null sets for a smooth positive volume -/

public section
namespace KAWA
open Set MeasureTheory
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Strict positivity needs a nonempty space. This formulation includes
the empty manifold, where the integral vanishes. -/
theorem integral_positiveVolumeMeasure_exp_pos_iff (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    {L : X → ℝ} (hL : Continuous L) :
    0 < (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω)) ↔ Nonempty X := by
  let : IsFiniteMeasure (positiveVolumeMeasure h₀ Ω) := positiveVolumeMeasure_isFiniteMeasure h₀ Ω
  let : (positiveVolumeMeasure h₀ Ω).IsOpenPosMeasure := positiveVolumeMeasure_isOpenPosMeasure h₀ Ω
  constructor
  · intro h
    by_contra hn
    let : IsEmpty X := not_nonempty_iff.mp hn
    rw [integral_of_isEmpty] at h
    exact lt_irrefl _ h
  · rintro ⟨x⟩
    exact hL.rexp.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ (Real.exp_pos _).le)
      (x := x) (Real.exp_pos _).ne'

/-- A pole set is null for every smooth positive volume as soon as the
weight represents an L¹ function for one smooth positive volume. -/
theorem positiveVolumeMeasure_poles_null (h₀ : IsKahler w₀)
    (Ω : PositiveVolume n X) (ψ : X → WithBot ℝ)
    (hL1 : ∃ (Θ : PositiveVolume n X) (g : X → ℝ), Integrable g (positiveVolumeMeasure h₀ Θ) ∧
      ∀ᵐ x ∂(positiveVolumeMeasure h₀ Θ), ψ x = (g x : WithBot ℝ)) :
    positiveVolumeMeasure h₀ Ω {x | ψ x = ⊥} = 0 := by
  obtain ⟨Θ,g,_,he⟩ := hL1
  have hμ : positiveVolumeMeasure h₀ Ω ≪ positiveVolumeMeasure h₀ Θ := by
    rw [positiveVolumeMeasure_eq_withDensity h₀ Ω Θ]
    exact withDensity_absolutelyContinuous _ _
  apply hμ
  apply measure_mono_null _ (ae_iff.mp he)
  intro x hx
  change ψ x = ⊥ at hx
  exact fun h ↦ WithBot.coe_ne_bot (h.symm.trans hx)

end KAWA
