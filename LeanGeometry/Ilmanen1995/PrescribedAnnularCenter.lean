module

public import LeanGeometry.Ilmanen1995.AnnularCenterIndex

/-! # The actual filling at the prescribed radius

Apply the annular density index at the original scale and the radial
decomposition on the selected filling only at an interior scale. The
index and mass estimates on the original component use the chart degree
of its unique filled centre.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → E}
    {q : E} {r L C ε : ℝ}

/-- The estimates and absolute winding are computed with the degree
at the unique filled point. The homeomorphism here may be the underlying
one of the inclusion diffeomorphism of the joint parametrization. -/
public theorem UnconditionalShrinkerAtlasData.prescribed_annular_center
    (hf : IsBranchedShrinkerParametrization ν Q f)
    (hends : ∃ δ > 0, ∀ s ∈ Ioc 0 δ, HasAnnularMassAt (ν (-1)) f q s)
    (V : Opens X) (i : D.atlas.manifold ≃ₜ V)
    (hiQ : (V : Set X) = f ⁻¹' Qᶜ) (hfi : ∀ y, f (i y).val = D.atlas.immersion y)
    (hq : q ∈ Q)
    (haway : ball q (r / 2) \ {q} ⊆ Qᶜ) {x : D.atlas.manifold}
    (hx : x ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}))
    (U : Opens D.atlas.manifold)
    (hU : (U : Set D.atlas.manifold) =
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x)
    (hreg : ∀ z ∈ U, letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC IR (atlasRadialSq D.atlas q) z ≠ 0)
    (hd : D.atlas.HasAnnularDensityIndex q r L C ε U) :
    ∃ p ∈ closure ((fun z ↦ (i z).val) '' (U : Set D.atlas.manifold)), f p = q ∧
      (∀ p' ∈ closure ((fun z ↦ (i z).val) '' (U : Set D.atlas.manifold)), f p' = q → p' = p) ∧
      ∃ κ : ℕ, HasChartIndex f p κ ∧ 0 < κ ∧ (κ : ℝ) * Real.pi ≤ L ∧
        D.atlas.regionMass U ≠ ⊤ ∧
        |(D.atlas.regionMass U).toReal - κ * Real.pi * (r/2)^2| ≤ C * ε^2 * r^2 ∧
        Tendsto (D.atlas.regionDensityRatio U q) (𝓝[>] 0) (𝓝 (κ : ℝ)) ∧
        (∀ s ∈ Ioc 0 (r/2),
          |(D.atlas.regionMeasure U (ball q s)).toReal - κ * Real.pi * s^2| ≤ C * ε^2 * (2*s)^2) ∧
        ∃ δ ∈ Icc 0 (C * ε^2), ∀ s ∈ Ioo 0 (r/2),
          ∃ (γ : ℝ → D.atlas.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
            k.natAbs = κ ∧ HasSliceWinding D.atlas.immersion
              ((U : Set D.atlas.manifold) ∩ D.atlas.immersion ⁻¹' sphere q s) q
              (sliceProjection e) s (2 * Real.pi) δ γ k := by
  obtain ⟨δ,hδ,hsmall⟩ := hends
  have hr : 0 < r/2 := (dist_nonneg (x := D.atlas.immersion x) (y := q)).trans_lt (mem_ball.mp hx.1)
  have hs := lt_min hδ hr
  let j : D.atlas.manifold → X := Subtype.val ∘ i
  have hj : IsOpenEmbedding j := V.isOpen.isOpenEmbedding_subtypeVal.comp i.isOpenEmbedding
  have he : range j = f ⁻¹' Qᶜ := by
    rw [← hiQ,show j = _ from rfl,range_comp,i.surjective.range_eq,image_univ,
      Subtype.range_val]
  obtain ⟨p,hp,hq',hu,hidx⟩ := D.annular_center_index hf hj he hfi haway hx U hU hreg hq
    ⟨hs,min_le_right _ _⟩ (hsmall _ ⟨hs,min_le_left _ _⟩)
  obtain ⟨κ,hκ,hL,hfin,he',hl,hall,hw⟩ := hd
  exact ⟨p,hp,hq',hu,κ,hidx κ hl,hκ,hL,hfin,he',hl,hall,hw⟩

end LeanGeometry.Ilmanen1995
