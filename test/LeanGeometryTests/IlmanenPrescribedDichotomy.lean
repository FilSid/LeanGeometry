module

import LeanGeometry.Ilmanen1995.PrescribedDichotomy
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.PrescribedDichotomy

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure E} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} {θ : E → ℝ} {Q : Set E}
    {B : ℝ → ℝ} {ε₀ ε R r η : ℝ} {q : E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

example
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hε : ε ∈ Ioc 0 ε₀) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε / R))
    (hball : ball q r ⊆ ball 0 R)
    (hsmall : Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2))
    (hη : η < 1 / 2)
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η)
    (x : D.atlas.manifold)
    (hx : x ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) :
    let V := connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x
    Nonempty (V ≃ₜ ↥(ball (0 : ℂ) 1)) ∨
      ((∀ y ∈ V,
        letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
        mfderiv IC IR (atlasRadialSq D.atlas q) y ≠ 0) ∧
        Nonempty (V ≃ₜ ↥(ball (0 : ℂ) 1 \ {0}))) := by
  intro V
  let _ := ChartedSpace.locallyPathConnectedSpace Plane D.atlas.manifold
  have ho : IsOpen V := ((isOpen_ball.sdiff isClosed_singleton).preimage
    D.atlas.continuous_immersion).connectedComponentIn
  let U : TopologicalSpace.Opens D.atlas.manifold := ⟨V, ho⟩
  rcases D.prescribed_disk_or_annulus hQ hε hR hr hball hsmall hη hlocal x hx U rfl with
    ⟨_, _, e, _⟩ | ha
  · exact Or.inl ⟨e⟩
  · exact Or.inr ha

section Abstract

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    [IsManifold IP ∞ X] [SecondCountableTopology X] [ConnectedSpace X]
    {f : X → ℝ} {a b : ℝ} (hf : ContMDiff IP IR ∞ f)
    (hr : ∀ x, f x ∈ Ioo a b)
    (hc : ∀ c d : ℝ, a < c → d < b → IsCompact (f ⁻¹' Icc c d))

include hf hr hc in
example (hreg : ∀ x, mvfderiv IP f x ≠ 0) (s : ℝ) (hs : s ∈ Ioo a b) :
    ∃ t : X → X, (∀ x, f (t x) = s) ∧ ∀ x, t (t x) = t x := by
  obtain ⟨T, _, h, _, hT⟩ := exists_smooth_level_transport hf hreg hr hc
  exact ⟨fun z ↦ T (s,z), h s hs, hT s hs s hs⟩

include hf hr hc in
example (hm : ∀ z, mvfderiv IP f z = 0 → ∀ᶠ w in 𝓝 z, f w ≤ f z → w = z)
    {x y : X} (hx : mvfderiv IP f x = 0) (hy : mvfderiv IP f y = 0) : x = y := by
  by_contra h
  exact (strict_global_minimum_of_critical hf hr hc hm hx y (Ne.symm h)).asymm
    (strict_global_minimum_of_critical hf hr hc hm hy x h)

include hf hr hc in
example (hm : ∀ z, mvfderiv IP f z = 0 → ∀ᶠ w in 𝓝 z, f w ≤ f z → w = z)
    {x : X} (hx : mvfderiv IP f x = 0) : Nonempty (X ≃ₜ ↥(ball (0 : ℂ) 1)) := by
  rcases radial_disk_or_annulus hf hr hc hm with ⟨_, _, _, e, _⟩ | ⟨h, _⟩
  · exact ⟨e⟩
  · exact (h x hx).elim

end Abstract

assert_no_sorry exists_smooth_level_transport
assert_no_sorry strict_global_minimum_of_critical
assert_no_sorry exists_regular_polar_homeomorph
assert_no_sorry mvfderiv_comp_open_inclusion_eq_zero_iff
assert_no_sorry radial_disk_or_annulus
assert_no_sorry fderiv_chartRadialSq_apply
assert_no_sorry strict_min_chartRadialSq_of_critical
assert_no_sorry EmbeddedShrinkerChartAtlas.contMDiff_radialSq
assert_no_sorry EmbeddedShrinkerChartAtlas.regular_radialSq_iff
assert_no_sorry EmbeddedShrinkerChartAtlas.strict_min_radialSq_of_critical
assert_no_sorry UnconditionalShrinkerAtlasData.isCompact_component_radial_band
assert_no_sorry UnconditionalShrinkerAtlasData.prescribed_disk_or_annulus

end LeanGeometryTests.PrescribedDichotomy
