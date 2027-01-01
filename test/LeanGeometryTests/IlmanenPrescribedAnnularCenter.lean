module

import LeanGeometry.Ilmanen1995.AnnularDensityTransfer
import LeanGeometry.Ilmanen1995.PrescribedAnnularCenter
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPrescribedAnnularCenter

open LeanGeometry.Ilmanen1995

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

local notation "IP" => 𝓘(ℝ, Plane)

example
    (hf : IsBranchedShrinkerParametrization ν Q f)
    (hends : ∃ δ > 0, ∀ s ∈ Ioc 0 δ, HasAnnularMassAt (ν (-1)) f q s)
    [ChartedSpace Plane D.atlas.manifold] [ChartedSpace Plane X]
    (V : Opens X) (i : Diffeomorph IP IP D.atlas.manifold V ∞)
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
    ∃ p : X, f p = q ∧ ∃ κ : ℕ, HasChartIndex f p κ ∧
      Tendsto (D.atlas.regionDensityRatio U q) (𝓝[>] 0) (𝓝 (κ : ℝ)) := by
  obtain ⟨p,_,hp,_,κ,hk,_,_,_,_,hl,_⟩ :=
    D.prescribed_annular_center hf hends V i.toHomeomorph hiQ hfi hq haway hx U hU hreg hd
  exact ⟨p,hp,κ,hk,hl⟩

example (hf : IsBranchedShrinkerParametrization ν Q f) (hq : q ∈ Q) (hr : 0 < r)
    (hz : ν (-1) {q} = 0) (hm : HasAnnularMassAt (ν (-1)) f q r) :
    ∃ k : ↥(f ⁻¹' {q}) → ℕ, (∀ x, HasChartIndex f x.val (k x)) ∧
      Tendsto (fun s ↦ (ν (-1)).real (ball q s) / (Real.pi * s^2)) (𝓝[>] 0)
        (𝓝 ((∑ᶠ x, k x : ℕ) : ℝ)) :=
  (hf.annular_indices_of_mass hq hr hz hm).fiber_density.2

assert_no_sorry image_component_eq_annulus
assert_no_sorry EmbeddedShrinkerChartAtlas.regionMeasure_eq_of_image
assert_no_sorry UnconditionalShrinkerAtlasData.annular_center_index
assert_no_sorry UnconditionalShrinkerAtlasData.prescribed_annular_center
assert_no_sorry tendsto_annular_density_sum
assert_no_sorry HasRadialFirstTerm.tendsto_counted_density
assert_no_sorry IsBranchedShrinkerParametrization.annular_density_of_mass
assert_no_sorry IsBranchedShrinkerParametrization.annular_indices_of_mass

end LeanGeometryTests.IlmanenPrescribedAnnularCenter
