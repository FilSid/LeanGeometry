module

public import LeanGeometry.Ilmanen1995.WeightedNormalVariation
public import LeanGeometry.Ilmanen1995.RadialExcessVariation

/-! # Radial excess from the material curvature budget -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
    {p₀ p : E} {s R β : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- Quantitative control of one limiting sheet on a ball where all
radial displacements are almost tangent to that sheet. -/
public theorem HasMaterialSheetLimits.integral_radialExcess_le
    (h : HasMaterialSheetLimits S p₀ s V)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W ν Λ C B)
    (j : Fin m) [IsFiniteMeasureOnCompacts (V j)]
    (hR : 0 < R) (hsub : ball p R ⊆ ball p₀ s)
    (hsmall : Λ (closedBall p R) < ENNReal.ofReal β)
    (harea : ∀ r ∈ Ioc (0:ℝ) R,
      (surfaceVarifoldMass (V j)).real (ball p r) ≤ Real.pi*2*r^2)
    (hs : ∀ᵐ q ∂V j, q.1 ∈ ball p R → ‖(q.1-p)-q.2.val (q.1-p)‖ ≤ (1/4)*‖q.1-p‖) :
    (∫ q in Prod.fst ⁻¹' ball p (R/2), ‖(q.1-p)-q.2.val (q.1-p)‖^2 ∂(V j)) ≤
      4624 * R^4 * β :=
  integral_radialExcess_le_of_weighted_variation hR harea hs
    (h.weighted_normal_variation_le hsel j hR hsub hsmall)

end LeanGeometry.Ilmanen1995
