module

public import LeanGeometry.Ilmanen1995.UniformFilledAnnularIndex
public import LeanGeometry.Ilmanen1995.UniformHalfBall

/-! # Disks or annuli with the degree of their filled centres

Both alternatives live on the same prescribed half-ball. The annular
index comes from the actual parametrization of the limit, without a
prior transversality assumption on the component.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- The alternatives for a single component, retaining both the
proper immersed map and the identification of the annular index. -/
@[expose] public def EmbeddedShrinkerChartAtlas.HasFilledHalfBallComponent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : EmbeddedShrinkerChartAtlas E)
    (q : E) (r L C ε : ℝ) (U : Opens A.manifold) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → E) (j : A.manifold → X) : Prop :=
  ∃ g : U → ↥(ball q (r / 2) \ {q}), (∀ z, (g z : E) = A.immersion z.val) ∧
    IsProperMap g ∧ ContMDiff IP 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) ∧
    (∀ z, Injective (mfderiv IP 𝓘(ℝ, E) (Subtype.val ∘ g) z)) ∧
    ((IsClosedEmbedding g ∧
      Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : U ↦ A.immersion x.val) ∧
      ∃ z : U, 0 < ‖A.immersion z.val - q‖ ∧
        (∀ w : U, w ≠ z → ‖A.immersion z.val - q‖ < ‖A.immersion w.val - q‖) ∧
        ∃ e : U ≃ₜ ↥(ball (0 : ℂ) 1), (e z : ℂ) = 0) ∨
    (Nonempty (U ≃ₜ ↥(ball (0 : ℂ) 1 \ {0})) ∧
      (∀ z ∈ U, letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
        mfderiv IC IR (atlasRadialSq A q) z ≠ 0) ∧
      ∃ p ∈ closure (j '' (U : Set A.manifold)), f p = q ∧
        (∀ p' ∈ closure (j '' (U : Set A.manifold)), f p' = q → p' = p) ∧
        ∃ κ : ℕ, HasChartIndex f p κ ∧ 0 < κ ∧ (κ : ℝ) * Real.pi ≤ L ∧
          A.regionMass U ≠ ⊤ ∧
          |(A.regionMass U).toReal - κ * Real.pi * (r/2)^2| ≤ C * ε^2 * r^2 ∧
          Tendsto (A.regionDensityRatio U q) (𝓝[>] 0) (𝓝 (κ : ℝ)) ∧
          (∀ s ∈ Ioc 0 (r/2),
            |(A.regionMeasure U (ball q s)).toReal - κ * Real.pi * s^2| ≤ C * ε^2 * (2*s)^2) ∧
          ∃ δ ∈ Icc 0 (C * ε^2), ∀ s ∈ Ioo 0 (r/2),
            ∃ (γ : ℝ → A.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
              k.natAbs = κ ∧ HasSliceWinding A.immersion
                ((U : Set A.manifold) ∩ A.immersion ⁻¹' sphere q s) q
                (sliceProjection e) s (2 * Real.pi) δ γ k))

/-- Forgetting the identification with the filled surface gives the
original half-ball result on this same component. -/
public theorem EmbeddedShrinkerChartAtlas.HasFilledHalfBallComponent.forget
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A : EmbeddedShrinkerChartAtlas E}
    {q : E} {r L C ε : ℝ} {U : Opens A.manifold} {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {f : X → E} {j : A.manifold → X}
    (h : A.HasFilledHalfBallComponent q r L C ε U f j) :
    A.HasHalfBallComponent q r L C ε U := by
  obtain ⟨g,hg,hp,hs,hi,hd | ha⟩ := h
  · exact ⟨g,hg,hp,hs,hi,Or.inl hd⟩
  obtain ⟨ht,hreg,_,_,_,_,κ,_,hκ,hL,hfin,he,_,_,hw⟩ := ha
  exact ⟨g,hg,hp,hs,hi,Or.inr ⟨ht,hreg,κ,hκ,hL,hfin,he,hw⟩⟩

/-- A single pair of constants controls all components for all admissible
choices of the surface, radius, exceptional point and filling. -/
public theorem exists_uniform_filled_half_ball (D : ℝ) :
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
        H.atlas.HasFilledHalfBallComponent q r (sliceLengthFactor D) C₁ ε U f
          (fun z ↦ (i z).val) := by
  obtain ⟨_,_,a,ha,hball⟩ := exists_uniform_half_ball D
  obtain ⟨C₁,hC,b,hb',hidx⟩ := exists_uniform_filled_annular_index D
  refine ⟨C₁,hC,min a b,lt_min ha hb',?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r H
    h hsel hd hQ hε hε₄ hR hr hb hm hq X _ _ f hf hends V i hiQ hfi x hx U hU
  obtain ⟨hea,heb⟩ := le_min_iff.mp hε₄
  obtain ⟨g,hg,hp,hs,hi,hDisk | hAnn⟩ := hball H h hsel hd hQ hε hea hR hr hb hm x hx U hU
  · exact ⟨g,hg,hp,hs,hi,Or.inl hDisk⟩
  obtain ⟨ht,hreg,_⟩ := hAnn
  exact ⟨g,hg,hp,hs,hi,Or.inr ⟨ht,hreg,hidx H h hsel hd hQ hε heb hR hr hb hm
    hq hf hends V i hiQ hfi x hx U hU hreg⟩⟩

end LeanGeometry.Ilmanen1995
