module

public import LeanGeometry.Ilmanen1995.LimitComponentBalls

/-! # Unit sheets on a prescribed ball

Near a crossing the ball can contain sheets that do not pass through its
center. Keep the local component sum, unit densities and exact support
counts, with a common upper area bound at every interior point.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {a s η : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ}

/-- Unit-density weak shrinkers with small mass excess on a common ball.
The center can lie on any of the sheets. -/
@[expose] public def HasLocalUnitSheets (W : Measure (SurfaceVarifoldPoint E))
    (θ : E → ℝ) (p : E) (s η : ℝ) {m : ℕ} (V : Fin m → Measure (SurfaceVarifoldPoint E)) : Prop :=
  0 < s ∧ IsLocalComponentSum W V (Metric.ball p s) ∧
  (∀ j, (∀ z ∈ Metric.ball p s, ∀ r ∈ Ioc (0 : ℝ) s,
      (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi * (1 + η) * r ^ 2) ∧
    IsWeakStaticSurfaceShrinkerOn (V j) (Metric.ball p s) ∧
    ∀ z ∈ Metric.ball p s, z ∈ (surfaceVarifoldMass (V j)).support →
      Tendsto (fun r ↦ (surfaceVarifoldMass (V j)).real (Metric.ball z r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 1)) ∧
  ∀ z ∈ Metric.ball p s,
    (z ∈ (surfaceVarifoldMass W).support ↔ ∃ j, z ∈ (surfaceVarifoldMass (V j)).support) ∧
    (z ∈ (surfaceVarifoldMass W).support →
      θ z = (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ))

/-- Recover this formulation from a family whose sheets all pass through
the center, using the upper area estimate of the approximating sequence. -/
public theorem HasLocalUnitComponents.sheets {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    {X : ℕ → ProperImmersedSurfaceSlice M E}
    (hc : HasLocalUnitComponents W θ p s V)
    (he : HasEmbeddedComponentSequence X p a s η V) (hη : 0 < η) :
    HasLocalUnitSheets W θ p s η V :=
  ⟨hc.1, hc.2.1, fun j ↦ ⟨fun _ hz _ hr ↦ he.mass_le hη j hz hr, (hc.2.2.1 j).2⟩,
    hc.2.2.2⟩

end LeanGeometry.Ilmanen1995
