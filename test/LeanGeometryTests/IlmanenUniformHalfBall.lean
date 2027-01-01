module

import LeanGeometry.Ilmanen1995.UniformHalfBall
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

namespace LeanGeometryTests.IlmanenUniformHalfBall

open LeanGeometry.Ilmanen1995 Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold ENNReal

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

assert_no_sorry UnconditionalShrinkerAtlasData.prescribed_half_ball_bound
assert_no_sorry UnconditionalShrinkerAtlasData.prescribed_disk_or_regular_annulus
assert_no_sorry exists_uniform_half_ball
assert_no_sorry EmbeddedShrinkerChartAtlas.normalHeight_le_from_minimum
assert_no_sorry IsSliceArgument.natAbs_eq_one_of_injOn
assert_no_sorry HasSliceWinding.injOn_of_one
assert_no_sorry EmbeddedShrinkerChartAtlas.short_slice_gap
assert_no_sorry EmbeddedShrinkerChartAtlas.regular_of_polar_coordinates
assert_no_sorry EmbeddedShrinkerChartAtlas.injOn_of_disk_core
assert_no_sorry EmbeddedShrinkerChartAtlas.injOn_of_disk_minimum
assert_no_sorry EmbeddedShrinkerChartAtlas.isSmoothEmbedding_of_proper_injOn

-- Extract the embedded disk or the properly immersed annulus on the
-- given component. The same index works for all weaker error exponents.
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
      ∀ x ∈ H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}),
        ∀ U : Opens H.atlas.manifold, (U : Set H.atlas.manifold) =
          connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x →
        ∃ g : U → ↥(ball q (r / 2) \ {q}), (∀ z, (g z : E) = H.atlas.immersion z.val) ∧
          IsProperMap g ∧ ContMDiff IP 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) ∧
          (∀ z, Injective (mfderiv IP 𝓘(ℝ, E) (Subtype.val ∘ g) z)) ∧
          ((Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) ∧
            Nonempty (U ≃ₜ ↥(ball (0 : ℂ) 1))) ∨
            (Nonempty (U ≃ₜ ↥(ball (0 : ℂ) 1 \ {0})) ∧
              ∃ κ : ℕ, 0 < κ ∧ H.atlas.regionMass U ≠ ⊤ ∧ ∀ α : ℝ, α ≤ 2 →
                |(H.atlas.regionMass U).toReal - κ * Real.pi * (r / 2)^2| ≤
                  C₁ * ε^α * r^2)) := by
  obtain ⟨C₁,hC₁,w,hw,h⟩ := exists_uniform_half_ball D
  refine ⟨C₁,hC₁,min w 1,lt_min hw zero_lt_one,?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r H
    hg hsel hd hQ hε he hR hr hb hm x hx U hU
  obtain ⟨hw',he'⟩ := le_min_iff.mp he
  obtain ⟨g,hg',hp,hs,hi,halt⟩ := h H hg hsel hd hQ hε hw' hR hr hb hm x hx U hU
  refine ⟨g,hg',hp,hs,hi,?_⟩
  rcases halt with ⟨_,hemb,_,_,_,e,_⟩ | ⟨ht,_,κ,hκ,_,hf,ha,_⟩
  · refine Or.inl ⟨?_,⟨e⟩⟩
    rw [show Subtype.val ∘ g = fun z : U ↦ H.atlas.immersion z.val from funext hg']
    exact hemb
  · refine Or.inr ⟨ht,κ,hκ,hf,fun α hα ↦ ha.trans ?_⟩
    have hpow := Real.rpow_le_rpow_of_exponent_ge hε.1 he' hα
    rw [Real.rpow_two] at hpow
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₁.le) (sq_nonneg r)

end LeanGeometryTests.IlmanenUniformHalfBall
