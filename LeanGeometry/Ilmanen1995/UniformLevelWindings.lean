module

public import LeanGeometry.Ilmanen1995.SmallRadiusSliceWinding
public import LeanGeometry.Ilmanen1995.AtlasCurvatureDecay
import Mathlib.Tactic.Positivity

/-! # Winding estimates from the original concentration bounds

Ilmanen (1995), Lemma 12. Use (23) at every chart lift, with constants
fixed before the flow and both manifolds. At a concentration point all
sufficiently small levels enjoy the resulting winding estimate.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- On every regular component the angle and projection errors are linear
in ε. The relative length error is quadratic. -/
public theorem exists_uniform_traversal_windings (D : ℝ) :
    ∃ K > (0 : ℝ), ∃ ε₄ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
      {Q : Set E} {q : E} {ε₀ ε R r : ℝ} (H : UnconditionalShrinkerAtlasData M E S W ν θ Q),
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B →
      ε ∈ Ioc 0 ε₀ → ε ≤ ε₄ → 0 < R → r ∈ Ioc 0 (ε / R) →
      ball q r ⊆ ball 0 R → Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2) →
      ∀ U : Set H.atlas.manifold, (∀ z ∈ U,
        ∀ w ∈ connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) z,
          letI : ChartedSpace ℂ H.atlas.manifold := atlasChartedSpaceComplex H.atlas
          mfderiv IC IR (atlasRadialSq H.atlas q) w ≠ 0) →
      ∀ s ∈ Ioo 0 (r / 2),
        H.atlas.HasBoundedTraversalWindings q s (sliceLengthFactor D)
          (16 * (K * ε)) (16 * (K * ε) * sliceLengthFactor D) U ∧
        (U = univ → H.atlas.HasBoundedLevelWindings q s (sliceLengthFactor D) (K * ε)) := by
  obtain ⟨K, hK, d₀, hd₀, hcurv⟩ := exists_prescribed_atlas_curvature_threshold D
  obtain ⟨w, hw, a, ha, hwind⟩ := exists_prescribed_slice_traversal_threshold D
  refine ⟨K, hK, min w (min d₀ (a / K)), lt_min hw (lt_min hd₀ (div_pos ha hK)), ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r H
    h hsel hd hQ hε he hR hr hb hm
  have hα : K * ε ∈ Icc (0 : ℝ) a :=
    ⟨mul_nonneg hK.le hε.1.le, by rw [mul_comm]; exact (le_div_iff₀ hK).mp (le_min_iff.mp
      (le_min_iff.mp he).2).2⟩
  exact hwind H h hsel hd hQ hε (le_min_iff.mp he).1 hR hr hb hm hα
    (hcurv h hsel hd H ⟨hε.1, (le_min_iff.mp (le_min_iff.mp he).2).1⟩)

/-- Interior levels around a concentration point need no regularity hypothesis. -/
public theorem exists_small_radius_windings (D : ℝ) :
    ∃ K > (0 : ℝ), ∃ ε₄ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
      {Q : Set E} {q : E} {ε₀ ε R : ℝ} (H : UnconditionalShrinkerAtlasData M E S W ν θ Q),
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B →
      q ∈ Q → ‖q‖ < R → ε ∈ Ioc 0 ε₀ → ε ≤ ε₄ →
      ∃ r > 0, ∀ s ∈ Ioo 0 r, H.atlas.HasBoundedLevelWindings q s (sliceLengthFactor D) (K * ε) := by
  obtain ⟨K, hK, d₀, hd₀, hcurv⟩ := exists_prescribed_atlas_curvature_threshold D
  obtain ⟨w, hw, a, ha, hwind⟩ := exists_small_radius_bounded_level_windings D
  refine ⟨K, hK, min w (min d₀ (a / K)), lt_min hw (lt_min hd₀ (div_pos ha hK)), ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R H
    h hsel hd hQ hq hqR hε he
  have hα : K * ε ∈ Icc (0 : ℝ) a :=
    ⟨mul_nonneg hK.le hε.1.le, by rw [mul_comm]; exact (le_div_iff₀ hK).mp (le_min_iff.mp
      (le_min_iff.mp he).2).2⟩
  exact hwind H h hsel hd hQ hq hqR hε (le_min_iff.mp he).1 hα
    (hcurv h hsel hd H ⟨hε.1, (le_min_iff.mp (le_min_iff.mp he).2).1⟩)

end LeanGeometry.Ilmanen1995
