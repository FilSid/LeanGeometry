module

public import LeanGeometry.Ilmanen1995.MatchedRegion
public import LeanGeometry.Ilmanen1995.AnnularChartDegrees
public import LeanGeometry.Ilmanen1995.NestedAnnularComponent
import LeanGeometry.Ilmanen1995.AnnularCenterEquiv
import Mathlib.Tactic.Linarith

/-! # The centre of a prescribed annular component

An annular component at the larger scale remains one component of
every smaller punctured ball. Passing through the open inclusion into
the filled surface identifies it with one of the measured small ends.
Its material density is therefore the degree of its unique centre.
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
    {i : D.atlas.manifold → X} {q : E} {r s : ℝ}

/-- The larger component has exactly one filled point over the centre
in its closure. Every integer obtained from its area ratio gives the
actual chart index at that point. -/
public theorem UnconditionalShrinkerAtlasData.annular_center_index
    (hf : IsBranchedShrinkerParametrization ν Q f)
    (hi : IsOpenEmbedding i) (hiQ : range i = f ⁻¹' Qᶜ)
    (hfi : ∀ y, f (i y) = D.atlas.immersion y)
    (haway : ball q (r / 2) \ {q} ⊆ Qᶜ) {x : D.atlas.manifold}
    (hx : x ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}))
    (U : Opens D.atlas.manifold)
    (hU : (U : Set D.atlas.manifold) =
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x)
    (hreg : ∀ z ∈ U, letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC IR (atlasRadialSq D.atlas q) z ≠ 0)
    (hq : q ∈ Q) (hs : s ∈ Ioc 0 (r/2)) (hd : HasAnnularMassAt (ν (-1)) f q s) :
    ∃ p ∈ closure (i '' (U : Set D.atlas.manifold)), f p = q ∧
      (∀ p' ∈ closure (i '' (U : Set D.atlas.manifold)), f p' = q → p' = p) ∧
      ∀ κ : ℕ, Tendsto (D.atlas.regionDensityRatio U q) (𝓝[>] 0) (𝓝 (κ:ℝ)) →
        HasChartIndex f p κ := by
  have : T2Space X := hf.t2
  obtain ⟨y,hy,hV,_⟩ := D.nested_regular_component haway hx U hU
    (fun z hz ↦ hreg z (hU.ge hz)) (2*s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hy hV
  let V := (U : Set D.atlas.manifold) ∩ D.atlas.immersion ⁻¹' ball q s
  let T := f ⁻¹' (ball q s \ {q})
  have ht : T ⊆ range i := by
    rw [hiQ]
    exact preimage_mono ((sdiff_subset_sdiff_left (ball_subset_ball hs.2)).trans haway)
  have hpre : i ⁻¹' T = D.atlas.immersion ⁻¹' (ball q s \ {q}) := by
    rw [show T = _ from rfl,← preimage_comp,show f ∘ i = D.atlas.immersion from funext hfi]
  have hy' : i y ∈ T := show y ∈ i ⁻¹' T from hpre.symm ▸ hy
  obtain ⟨n,ψ,_,he,hrad,hp,hcov,_,_,_⟩ := hd
  obtain ⟨j,hj⟩ := image_component_eq_annulus hi ht he hp hcov hy'
  rw [hpre,hV] at hj
  have hv : V ⊆ (U : Set D.atlas.manifold) := inter_subset_left
  obtain ⟨w,hwq,hwp⟩ := exists_center_of_radial_annulus hf.proper j hs.1 hrad
  refine ⟨w,closure_mono (hj.ge.trans (image_mono hv)) hwp,hwq,?_,?_⟩
  · intro p hcl hpq
    have hcl' : p ∈ closure (range (ψ j)) := by
      rw [← hj,mem_closure_iff_nhds]
      intro N hN
      have hb : f ⁻¹' ball q s ∈ 𝓝 p :=
        hf.proper.continuous.continuousAt.preimage_mem_nhds (by rw [hpq]; exact ball_mem_nhds _ hs.1)
      obtain ⟨_,⟨hz,hb'⟩,z,hzU,rfl⟩ := mem_closure_iff_nhds.mp hcl _ (inter_mem hN hb)
      exact ⟨i z,hz,z,⟨hzU,show D.atlas.immersion z ∈ ball q s from (hfi z) ▸ hb'⟩,rfl⟩
    exact center_unique_of_annulus hf.proper (hf.finite_fiber q) hs.1 j (he j).continuous
      (hrad j) hpq hcl' hwq hwp
  · intro κ hκ
    have heq := D.atlas.regionMeasure_eq_of_image hi.injective (he j).injective hfi hj
    have hv' := D.atlas.regionDensityRatio_eventuallyEq (U := U) (V := V) (q := q) hs.1
      (fun _ hz ↦ ⟨fun h ↦ ⟨h,hz.1⟩,fun h ↦ h.1⟩)
    have ht' := hκ.congr' hv'
    unfold EmbeddedShrinkerChartAtlas.regionDensityRatio V at ht'
    rw [heq] at ht'
    exact hf.chart_index_of_annulus hq hs.1 he hrad hp hcov j hwq hwp ht'

end LeanGeometry.Ilmanen1995
