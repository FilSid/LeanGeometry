module

public import LeanGeometry.Ilmanen1995.ConformalPunctureFilling
public import LeanGeometry.Ilmanen1995.AtlasAnnularMass
public import Mathlib.Geometry.Manifold.Diffeomorph
import LeanGeometry.Ilmanen1995.AtlasGenusUnconditionalBound
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-! # Parametrization, multiplicity and genus for the same filled surface

Ilmanen (1995), §4, Theorem 1, pp. 20–21. The density in (ii) is the mass of a
ball divided by `π r²` in the limit. The comparison on open subsets away from
`Q` is with the regular limit atlas. The subsequent comparison with excised
material slices in (iii) requires a separate construction.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- A proper branched parametrization of the negative-time supports. The complex
coordinate charts describe a real surface. Its plane charts are obtained by the
fixed real-linear identification of `ℂ` with `ℝ × ℝ`. The equation has no division
by the conformal factor, so it also applies where both first derivatives vanish. -/
public structure IsBranchedShrinkerParametrization
    {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (ν : ℝ → Measure E) (Q : Set E) (f : X → E) : Prop where
  t2 : T2Space X
  secondCountable : SecondCountableTopology X
  isManifold_complex : IsManifold IC ∞ X
  isManifold_plane :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    IsManifold IP ∞ X
  smooth_complex : ContMDiff IC 𝓘(ℝ, E) ∞ f
  smooth_plane :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    ContMDiff IP 𝓘(ℝ, E) ∞ f
  proper : IsProperMap f
  range_eq : range f = (ν (-1)).support
  support_eq : ∀ s < 0, (ν s).support = range (fun x ↦ Real.sqrt (-s) • f x)
  /-- Conformality and the parametrized shrinker equation on a chart about every point. -/
  conformal : ∀ x : X, ∃ e ∈ IsManifold.maximalAtlas IC ∞ X,
    x ∈ e.source ∧ ContDiffOn ℝ ∞ (f ∘ e.symm) e.target ∧
      ∀ w ∈ e.target,
        let g := f ∘ e.symm
        let d₁ := fderiv ℝ g w 1
        let d₂ := fderiv ℝ g w Complex.I
        ‖d₁‖ = ‖d₂‖ ∧ ⟪d₁, d₂⟫_ℝ = 0 ∧
          Δ g w + (1 / 2 : ℝ) •
            (‖d₁‖ ^ 2 • g w - ⟪g w, d₁⟫_ℝ • d₁ - ⟪g w, d₂⟫_ℝ • d₂) = 0
  immersion :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    ∀ x ∈ (univ : Set X) \ (f ⁻¹' Q),
      Injective (mfderiv IP 𝓘(ℝ, E) f x) ∧ Injective (mfderiv IC 𝓘(ℝ, E) f x)
  isClosed_preimage : IsClosed (f ⁻¹' Q)
  isDiscrete_preimage : IsDiscrete (f ⁻¹' Q)
  branch_subset :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    branchLocus f ⊆ f ⁻¹' Q
  isClosed_branchLocus :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    IsClosed (branchLocus f)
  isDiscrete_branchLocus :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    IsDiscrete (branchLocus f)
  branch_image_subset :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    f '' branchLocus f ⊆ Q
  /-- The normalized area density at every support point outside `Q` counts the sheets above it. -/
  regular_fiber : ∀ z ∈ (ν (-1)).support \ Q,
    (f ⁻¹' {z}).Finite ∧
      Tendsto (fun r ↦ (ν (-1)).real (Metric.ball z r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 (Nat.card (f ⁻¹' {z}) : ℝ))

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The actual annuli in the parameter surface and their contribution to the measure. -/
@[expose] public def HasAnnularMassAt {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (f : X → E) (q : E) (r : ℝ) : Prop :=
  ∃ (n : ℕ) (ψ : Fin n → 𝔻* → X), 0 < n ∧
    (∀ i, IsOpenEmbedding (ψ i)) ∧
    (∀ i z, ‖f (ψ i z) - q‖ = r * ‖(z : ℂ)‖) ∧
    Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))) ∧
    f ⁻¹' (ball q r \ {q}) = ⋃ i, range (ψ i) ∧
    (∀ i, ∀ K : Set E, IsCompact K → K ⊆ ball q r \ {q} →
      IsCompact ((f ∘ ψ i) ⁻¹' K)) ∧
    (∀ i, Measurable (fun z ↦
      (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))) ∧
    μ.restrict (ball q r \ {q}) =
      ∑ i, (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))

private theorem HasAnnularMassAt.punctureFilling {Y ι E : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {g : Y → E} {q : E} {r : ℝ} {Q : Set E}
    {φ : ι → 𝔻* → Y} {c : ι → E} (hends : HasAnnularMassAt μ g q r)
    (hemb : ∀ i, IsOpenEmbedding (φ i)) (hc : ∀ i, c i ∈ Q) (hiso : ball q r ∩ Q ⊆ {q}) :
    HasAnnularMassAt μ (PunctureFilling.extend (φ := φ) g c) q r := by
  let f : PunctureFilling φ → E := PunctureFilling.extend g c
  change HasAnnularMassAt μ f q r
  let u := PunctureFilling.incl φ
  have hu := PunctureFilling.isOpenEmbedding_incl (φ := φ) (fun i ↦ (hemb i).continuous)
  obtain ⟨n, ψ, hn, he, hrad, hp, hcov, hK, hm, hmass⟩ := hends
  refine ⟨n, fun i ↦ u ∘ ψ i, hn, fun i ↦ hu.comp (he i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i z
    change ‖PunctureFilling.extend g c (PunctureFilling.incl φ (ψ i z)) - q‖ = _
    rw [PunctureFilling.extend_incl]
    exact hrad i z
  · intro i j hij
    rw [range_comp, range_comp]
    exact Set.disjoint_image_of_injective hu.injective (hp hij)
  · ext x
    induction x using PunctureFilling.induction with
    | incl y =>
      simp only [mem_preimage, f, PunctureFilling.extend_incl]
      change y ∈ g ⁻¹' (ball q r \ {q}) ↔ _
      rw [hcov]
      simp only [range_comp, ← image_iUnion, u]
      exact ⟨fun h ↦ mem_image_of_mem _ h, fun ⟨z, hz, e⟩ ↦ hu.injective e ▸ hz⟩
    | center i =>
      have hx : c i ∉ ball q r \ {q} := fun hz ↦ hz.2 (hiso ⟨hz.1, hc i⟩)
      simp only [mem_preimage, f, PunctureFilling.extend_center, hx, false_iff]
      rintro hmem
      obtain ⟨j, z, hz⟩ := mem_iUnion.mp hmem
      exact PunctureFilling.incl_ne_center _ _ hz

  all_goals
    have hh (i : Fin n) : f ∘ (u ∘ ψ i) = g ∘ ψ i :=
      funext fun z ↦ PunctureFilling.extend_incl _ _ _
    simp only [hh]
    assumption

section

universe uE

variable {M : Type} {E : Type uE}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}
    {ε : ℝ} {Q : Set E} {G : ℕ}

/-- The annuli over each sufficiently small punctured ball lie on the same
conformal filling that realizes the genus and the regular densities. -/
public theorem exists_branchedShrinkerParametrization_with_inclusion
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : 0 < ε) (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    letI : ChartedSpace Plane D.atlas.manifold := chartedSpacePlaneOfComplex D.atlas.manifold
    ∃ (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      IsBranchedShrinkerParametrization ν Q f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞) ∧
      (∀ z ∈ (ν (-1)).support \ Q, (Nat.card (f ⁻¹' {z}) : ℝ) = θ z) ∧
      (∀ q ∈ Q, ∃ δ > 0, ∀ r ∈ Ioc 0 δ, HasAnnularMassAt (ν (-1)) f q r) ∧
      (∃ (V : TopologicalSpace.Opens X) (i : Diffeomorph IP IP D.atlas.manifold V ∞),
        (V : Set X) = f ⁻¹' Qᶜ ∧ ∀ y, f (i y).val = D.atlas.immersion y) ∧
      ∀ (U : Set E) (_ : IsOpen U), U ⊆ Qᶜ →
        ∃ (hV₁ : IsOpen (D.atlas.immersion ⁻¹' U)) (hV₂ : IsOpen (f ⁻¹' U)),
          letI : ChartedSpace Plane ↥(D.atlas.immersion ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨D.atlas.immersion ⁻¹' U, hV₁⟩)
          letI : ChartedSpace Plane ↥(f ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨f ⁻¹' U, hV₂⟩)
          Nonempty (Diffeomorph IP IP ↥(D.atlas.immersion ⁻¹' U) ↥(f ⁻¹' U) ∞) := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  let _ : ChartedSpace Plane D.atlas.manifold := chartedSpacePlaneOfComplex D.atlas.manifold
  obtain ⟨ι, φ, c, hemb, hcharts, hT2, hsc, hMC, hMP, hc, _, hfin, hfC, hfP, hproper,
    hrange, _, hclosed, hdisc, hconf, himm, hsub, hclB, hdiscB, himage, _, _, _, _,
    hfib, hscale, hbridge⟩ := exists_conformal_punctureFilling_branched_shrinker h hsel hQ D
  let X := PunctureFilling φ
  let _ : ChartedSpace ℂ X := PunctureFilling.chartedSpace hemb
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  let f : X → E := PunctureFilling.extend D.atlas.immersion c
  have hgenus := unconditional_materialTwiceCappedGenus_punctureFilling_le h hsel hQ hε D
    hemb hcharts hT2 hc hfin hG
  have hends (q : E) (hq : q ∈ Q) :
      ∃ δ > 0, ∀ r ∈ Ioc 0 δ, HasAnnularMassAt (ν (-1)) f q r := by
    obtain ⟨δ, hδ, hiso, hends⟩ := D.exists_annular_ends_with_mass h hsel hQ q hq
    refine ⟨δ, hδ, fun r hr ↦ ?_⟩
    exact HasAnnularMassAt.punctureFilling (hends r hr) hemb hc
      ((inter_subset_inter_left Q (ball_subset_ball hr.2)).trans hiso)
  have _ : IsManifold IC ∞ D.atlas.manifold := atlasIsManifoldComplex D.atlas
  have _ : IsManifold IP ∞ D.atlas.manifold := isManifoldPlaneOfComplex D.atlas.manifold
  let i : D.atlas.manifold → X := PunctureFilling.incl φ
  have hi : IsLocalDiffeomorph IP IP ∞ i := by
    intro y
    have heq : (chartAt Plane (i y)) ∘ i = chartAt Plane y := by
      funext z
      change Complex.equivRealProdCLM (chartAt ℂ (PunctureFilling.incl φ y)
        (PunctureFilling.incl φ z)) = Complex.equivRealProdCLM (chartAt ℂ y z)
      rw [PunctureFilling.chartAt_incl_apply_incl hemb]
    apply IsLocalDiffeomorphAt.of_comp_left (K := IP) (f := chartAt Plane (i y))
    · rw [heq]
      exact (chartAt Plane y).isLocalDiffeomorphAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source _ _)
    · exact (chartAt Plane (i y)).isLocalDiffeomorphAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (i y)) (mem_chart_source _ _)
    · exact (PunctureFilling.isOpenEmbedding_incl (fun j ↦ (hemb j).continuous)).continuous.continuousAt
  have hr : range i = f ⁻¹' Qᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hy : D.atlas.immersion y ∈ (ν (-1)).support \ Q := by
        rw [← D.range_eq]
        exact mem_range_self _
      simpa only [mem_preimage, f, i, PunctureFilling.extend_incl, mem_compl_iff] using hy.2
    · intro hx
      induction x using PunctureFilling.induction with
      | incl y => exact mem_range_self _
      | center j =>
        simp only [mem_preimage, f, PunctureFilling.extend_center, mem_compl_iff] at hx
        exact (hx (hc j)).elim
  refine ⟨X, inferInstance, inferInstance, f, ?_, hgenus, fun z hz ↦ (hfib z hz).2, hends,
    ⟨hi.image, hi.diffeomorphOfInjective PunctureFilling.incl_injective, hr,
      fun y ↦ by
        rw [hi.coe_diffeomorphOfInjective_apply]
        exact PunctureFilling.extend_incl _ _ _⟩, hbridge⟩
  refine {
    t2 := hT2
    secondCountable := hsc
    isManifold_complex := hMC
    isManifold_plane := hMP
    smooth_complex := hfC
    smooth_plane := hfP
    proper := hproper
    range_eq := hrange
    support_eq := hscale
    conformal := hconf
    immersion := himm
    isClosed_preimage := hclosed
    isDiscrete_preimage := hdisc
    branch_subset := hsub
    isClosed_branchLocus := hclB
    isDiscrete_branchLocus := hdiscB
    branch_image_subset := himage
    regular_fiber := ?_ }
  intro z hz
  obtain ⟨hfinite, hcard⟩ := hfib z hz
  refine ⟨hfinite, ?_⟩
  obtain ⟨_, _, _, hmass, _, _, htan, _⟩ := h
  have hzW : z ∈ (surfaceVarifoldMass W).support := by rw [hmass]; exact hz.1
  have hdensity := (htan z hzW).2.1
  rw [hmass] at hdensity
  rw [hcard]
  exact hdensity

/-- Retain the annular mass and the comparison over every open set away from the punctures. -/
public theorem exists_branchedShrinkerParametrization_with_ends
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : 0 < ε) (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    letI : ChartedSpace Plane D.atlas.manifold := chartedSpacePlaneOfComplex D.atlas.manifold
    ∃ (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      IsBranchedShrinkerParametrization ν Q f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞) ∧
      (∀ z ∈ (ν (-1)).support \ Q, (Nat.card (f ⁻¹' {z}) : ℝ) = θ z) ∧
      (∀ q ∈ Q, ∃ δ > 0, ∀ r ∈ Ioc 0 δ, HasAnnularMassAt (ν (-1)) f q r) ∧
      ∀ (U : Set E) (_ : IsOpen U), U ⊆ Qᶜ →
        ∃ (hV₁ : IsOpen (D.atlas.immersion ⁻¹' U)) (hV₂ : IsOpen (f ⁻¹' U)),
          letI : ChartedSpace Plane ↥(D.atlas.immersion ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨D.atlas.immersion ⁻¹' U, hV₁⟩)
          letI : ChartedSpace Plane ↥(f ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨f ⁻¹' U, hV₂⟩)
          Nonempty (Diffeomorph IP IP ↥(D.atlas.immersion ⁻¹' U) ↥(f ⁻¹' U) ∞) := by
  obtain ⟨X, tX, cX, f, hf, hg, hcard, hends, _, hbridge⟩ :=
    exists_branchedShrinkerParametrization_with_inclusion h hsel hQ hε D hG
  exact ⟨X, tX, cX, f, hf, hg, hcard, hends, hbridge⟩

/-- Fill the given atlas once. The same map realizes the multiplicity and the
same surface satisfies the genus bound and agrees up to diffeomorphism with
the atlas over every open subset of the complement of `Q`. -/
public theorem exists_branchedShrinkerParametrization_of_atlas
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : 0 < ε) (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    letI : ChartedSpace Plane D.atlas.manifold := chartedSpacePlaneOfComplex D.atlas.manifold
    ∃ (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      IsBranchedShrinkerParametrization ν Q f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞) ∧
      (∀ z ∈ (ν (-1)).support \ Q, (Nat.card (f ⁻¹' {z}) : ℝ) = θ z) ∧
      ∀ (U : Set E) (_ : IsOpen U), U ⊆ Qᶜ →
        ∃ (hV₁ : IsOpen (D.atlas.immersion ⁻¹' U)) (hV₂ : IsOpen (f ⁻¹' U)),
          letI : ChartedSpace Plane ↥(D.atlas.immersion ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨D.atlas.immersion ⁻¹' U, hV₁⟩)
          letI : ChartedSpace Plane ↥(f ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨f ⁻¹' U, hV₂⟩)
          Nonempty (Diffeomorph IP IP ↥(D.atlas.immersion ⁻¹' U) ↥(f ⁻¹' U) ∞) := by
  obtain ⟨X, tX, cX, f, hf, hg, hcard, _, hbridge⟩ :=
    exists_branchedShrinkerParametrization_with_ends h hsel hQ hε D hG
  exact ⟨X, tX, cX, f, hf, hg, hcard, hbridge⟩

end

end LeanGeometry.Ilmanen1995
