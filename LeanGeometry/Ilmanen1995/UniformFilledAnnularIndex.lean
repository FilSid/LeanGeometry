module

public import LeanGeometry.Ilmanen1995.PrescribedAnnularCenter
public import LeanGeometry.Ilmanen1995.UniformBranchDensity

/-! # Uniform comparison with the degree of the identified filled point

Apply the result to the regular annular alternative, keeping the
constants uniform and the original prescribed radius unchanged.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- The absolute winding and the mass approximation at all levels use
the degree of the same filled point. The material inclusion can be the
homeomorphism underlying the joint parametrization diffeomorphism. -/
public theorem exists_uniform_filled_annular_index (D : ℝ) :
    ∃ C₁ > (0 : ℝ), ∃ ε₄ > (0 : ℝ),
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
      q ∈ Q → ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → E},
      IsBranchedShrinkerParametrization ν Q f →
      (∃ δ > 0, ∀ s ∈ Ioc 0 δ, HasAnnularMassAt (ν (-1)) f q s) →
      ∀ (V : Opens X) (i : H.atlas.manifold ≃ₜ V),
      (V : Set X) = f ⁻¹' Qᶜ → (∀ y, f (i y).val = H.atlas.immersion y) →
      ∀ x ∈ H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}), ∀ U : Opens H.atlas.manifold,
        (U : Set H.atlas.manifold) =
          connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x →
        (∀ z ∈ U, letI : ChartedSpace ℂ H.atlas.manifold := atlasChartedSpaceComplex H.atlas
          mfderiv IC IR (atlasRadialSq H.atlas q) z ≠ 0) →
        ∃ p ∈ closure ((fun z ↦ (i z).val) '' (U : Set H.atlas.manifold)), f p = q ∧
          (∀ p' ∈ closure ((fun z ↦ (i z).val) '' (U : Set H.atlas.manifold)), f p' = q → p' = p) ∧
          ∃ κ : ℕ, HasChartIndex f p κ ∧ 0 < κ ∧ (κ : ℝ) * Real.pi ≤ sliceLengthFactor D ∧
            H.atlas.regionMass U ≠ ⊤ ∧
            |(H.atlas.regionMass U).toReal - κ * Real.pi * (r/2)^2| ≤ C₁ * ε^2 * r^2 ∧
            Tendsto (H.atlas.regionDensityRatio U q) (𝓝[>] 0) (𝓝 (κ : ℝ)) ∧
            (∀ s ∈ Ioc 0 (r/2),
              |(H.atlas.regionMeasure U (ball q s)).toReal - κ * Real.pi * s^2| ≤ C₁ * ε^2 * (2*s)^2) ∧
            ∃ δ ∈ Icc 0 (C₁ * ε^2), ∀ s ∈ Ioo 0 (r/2),
              ∃ (γ : ℝ → H.atlas.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
                k.natAbs = κ ∧ HasSliceWinding H.atlas.immersion
                  ((U : Set H.atlas.manifold) ∩ H.atlas.immersion ⁻¹' sphere q s) q
                  (sliceProjection e) s (2 * Real.pi) δ γ k := by
  obtain ⟨C₁,hC,e,he,hu⟩ := exists_uniform_annular_density_index D
  refine ⟨C₁,hC,e,he,?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r H
    h hsel hd hQ hε hε₄ hR hr hb hm hq X _ _ f hf hends V i hiQ hfi x hx U hU hreg
  have haway : ball q (r / 2) \ {q} ⊆ Qᶜ := by
    intro z hz hzQ
    rw [hQ.1] at hzQ
    have hz' : z ∈ ball q r \ {q} := ⟨ball_subset_ball (half_le_self hr.1.le) hz.1,hz.2⟩
    exact hm.not_ge ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)).trans
      (le_trans hzQ (measure_mono (singleton_subset_iff.mpr hz'))))
  exact H.prescribed_annular_center hf hends V i hiQ hfi hq haway hx U hU hreg
    (hu H h hsel hd hQ hε hε₄ hR hr hb hm x hx U hU hreg)

end LeanGeometry.Ilmanen1995
