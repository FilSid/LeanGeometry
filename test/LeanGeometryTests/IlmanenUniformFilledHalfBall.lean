module

import LeanGeometry.Ilmanen1995.UniformFilledHalfBall
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenUniformFilledHalfBall

open LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

example (D : ℝ) :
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
      ∀ [ChartedSpace (ℝ × ℝ) X]
        (V : Opens X) (i : Diffeomorph IP IP H.atlas.manifold V ∞),
      (V : Set X) = f ⁻¹' Qᶜ → (∀ y, f (i y).val = H.atlas.immersion y) →
      ∀ x ∈ H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}), ∀ U : Opens H.atlas.manifold,
        (U : Set H.atlas.manifold) =
          connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x →
        H.atlas.HasHalfBallComponent q r (sliceLengthFactor D) C₁ ε U ∧
        (Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : U ↦ H.atlas.immersion x.val) ∨
          ∃ p ∈ closure ((fun z ↦ (i z).val) '' (U : Set H.atlas.manifold)), f p = q ∧
          ∃ κ : ℕ, HasChartIndex f p κ ∧
            |(H.atlas.regionMass U).toReal - κ * Real.pi * (r/2)^2| ≤ C₁ * ε^2 * r^2 ∧
            ∃ δ ∈ Icc 0 (C₁ * ε^2), ∀ s ∈ Ioo 0 (r/2),
              ∃ (γ : ℝ → H.atlas.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
                k.natAbs = κ ∧ HasSliceWinding H.atlas.immersion
                  ((U : Set H.atlas.manifold) ∩ H.atlas.immersion ⁻¹' sphere q s) q
                  (sliceProjection e) s (2 * Real.pi) δ γ k) := by
  obtain ⟨C₁,hC,e,he,hu⟩ := exists_uniform_filled_half_ball D
  refine ⟨C₁,hC,e,he,?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r H
    h hsel hd hQ hε hε₄ hR hr hb hm hq X _ _ f hf hends _ V i hiQ hfi x hx U hU
  have hfull := hu H h hsel hd hQ hε hε₄ hR hr hb hm hq hf hends V i.toHomeomorph
    hiQ hfi x hx U hU
  refine ⟨hfull.forget,?_⟩
  obtain ⟨_,_,_,_,_,hDisk | hAnn⟩ := hfull
  · exact Or.inl hDisk.2.1
  obtain ⟨_,_,p,hp,hq',_,κ,hidx,_,_,_,herr,_,_,hw⟩ := hAnn
  exact Or.inr ⟨p,hp,hq',κ,hidx,herr,hw⟩

assert_no_sorry EmbeddedShrinkerChartAtlas.HasFilledHalfBallComponent.forget
assert_no_sorry exists_uniform_filled_half_ball

end LeanGeometryTests.IlmanenUniformFilledHalfBall
