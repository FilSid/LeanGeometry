module

import LeanGeometry.Ilmanen1995.NestedAnnularComponent
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

namespace LeanGeometryTests.IlmanenNestedAnnularComponent

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {q : E} {r : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

example
    (haway : ball q (r / 2) \ {q} ⊆ Qᶜ) {x : D.atlas.manifold}
    (hx : x ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}))
    (U : TopologicalSpace.Opens D.atlas.manifold)
    (hU : (U : Set D.atlas.manifold) =
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x)
    (hreg : ∀ y ∈ connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x,
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC IR (atlasRadialSq D.atlas q) y ≠ 0)
    (s : ℝ) (hs : s ∈ Ioc 0 r) (t : ℝ) (ht : t ∈ Ioc 0 s) :
    ∃ y ∈ D.atlas.immersion ⁻¹' (ball q (s / 2) \ {q}),
    ∃ w ∈ D.atlas.immersion ⁻¹' (ball q (t / 2) \ {q}),
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (t / 2) \ {q})) w =
        connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (s / 2) \ {q})) y ∩
          D.atlas.immersion ⁻¹' ball q (t / 2) ∧
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (t / 2) \ {q})) w =
        (U : Set D.atlas.manifold) ∩ D.atlas.immersion ⁻¹' ball q (t / 2) := by
  obtain ⟨y,hy,he,hr⟩ := D.nested_regular_component haway hx U hU hreg s hs
  let V : TopologicalSpace.Opens D.atlas.manifold :=
    ⟨(U : Set D.atlas.manifold) ∩ D.atlas.immersion ⁻¹' ball q (s / 2),
      U.isOpen.inter (isOpen_ball.preimage D.atlas.continuous_immersion)⟩
  have hs' : ball q (s / 2) \ {q} ⊆ Qᶜ :=
    (sdiff_subset_sdiff_left (ball_subset_ball (by linarith [hs.2] : s / 2 ≤ r / 2))).trans haway
  obtain ⟨w,hw,he',_⟩ := D.nested_regular_component hs' hy V he.symm
    (fun z hz ↦ hr z (he.le hz)) t ht
  refine ⟨y,hy,w,hw,by rw [he]; exact he',?_⟩
  rw [he']
  exact Subset.antisymm (fun _ h ↦ ⟨h.1.1,h.2⟩) (fun _ h ↦
    ⟨⟨h.1, ball_subset_ball (by linarith [ht.2] : t / 2 ≤ s / 2) h.2⟩, h.2⟩)

assert_no_sorry EmbeddedShrinkerChartAtlas.isConnected_inner_annulus
assert_no_sorry UnconditionalShrinkerAtlasData.nested_regular_component

end LeanGeometryTests.IlmanenNestedAnnularComponent
