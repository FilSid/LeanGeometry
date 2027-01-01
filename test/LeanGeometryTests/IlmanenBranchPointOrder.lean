module

import LeanGeometry.Ilmanen1995.BranchPointOrder
import LeanGeometry.Ilmanen1995.ConformalPunctureFilling
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenBranchPointOrder

open LeanGeometry.Ilmanen1995
open Complex Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

theorem filledOrderClient.{uM, uE}
    {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {Q : Set E} {ε : ℝ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    letI : ChartedSpace Plane D.atlas.manifold :=
      @chartedSpacePlaneOfComplex D.atlas.manifold _ (atlasChartedSpaceComplex D.atlas)
    ∃ (ι : Type uE) (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E)
      (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
      let X := PunctureFilling φ
      letI : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
      letI : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ (PunctureFilling.chartedSpace hφ_emb)
      let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
      Q ⊆ range c ∧ θ_map ⁻¹' Q = range (PunctureFilling.center φ) ∧
      ∀ x ∈ θ_map ⁻¹' Q, ∃ e ∈ IsManifold.maximalAtlas IC ∞ X,
        x ∈ e.source ∧
        let G := fun z : ℂ ↦ θ_map (e.symm (z + e x)) - θ_map x
        ∃ n a, HasRadialFirstTerm G n a ∧ (IsBranchPoint θ_map x ↔ 0 < n) ∧
          (∀ᶠ R in 𝓝[>] (0:ℝ), ∀ z ∈ ball (0:ℂ) R \ {0}, Injective (fderiv ℝ G z)) ∧
          ∀ (m : ℝ → ℝ) (k : ℕ),
            (∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
              m s = ∫ z in {z ∈ ball (0:ℂ) R | ‖G z‖ < s}, ‖fderiv ℝ G z‖ ^ 2) →
            Tendsto (fun s ↦ m s / (Real.pi * s ^ 2)) (𝓝[>] 0) (𝓝 (k : ℝ)) →
            HasFirstTerm G k := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  let _ : ChartedSpace Plane D.atlas.manifold :=
    @chartedSpacePlaneOfComplex D.atlas.manifold _ (atlasChartedSpaceComplex D.atlas)
  obtain ⟨ι,φ,c,he,_,_,_,hMan,_,_,hsurj,_,hθ,_,_,_,hpre,_,hd,hchart,_⟩ :=
    exists_conformal_punctureFilling_branched_shrinker h hsel hQ D
  let _ : ChartedSpace ℂ (PunctureFilling φ) := PunctureFilling.chartedSpace he
  refine ⟨ι,φ,c,he,hsurj,hpre,?_⟩
  intro x hx
  obtain ⟨e,he',he₀,hs,hc⟩ := hchart x
  obtain ⟨n,a,ha⟩ := hasRadialFirstTerm_of_conformal_chart hx hd e he₀ hs hc
  refine ⟨e,he',he₀,n,a,ha,ha.isBranchPoint_iff (hθ.mdifferentiableAt (by simp)) he' he₀,?_,?_⟩
  · filter_upwards [ha.eventually_chart_regular] with R hR
    exact fun z hz ↦ (hR.2 z hz).2.1
  · intro m k hm hk
    rw [← ha.degree_eq_of_density hm hk]
    exact ha.first

assert_no_sorry branchPotential_smooth
assert_no_sorry laplacian_branchPotential_nonneg
assert_no_sorry exists_frequent_power_lt_of_conformal
assert_no_sorry exists_first_term_of_frequent_power_lt
assert_no_sorry HasFirstTerm.taylor_remainder
assert_no_sorry exists_first_term_of_conformal_shrinker
assert_no_sorry originTerm_smul
assert_no_sorry hasFDerivAt_originTerm
assert_no_sorry originTerm_fderiv_self
assert_no_sorry HasFirstTerm.derivative
assert_no_sorry clm_norm_orthogonal
assert_no_sorry HasFirstTerm.conformal_derivative
assert_no_sorry HasFirstTerm.exists_radial_norm
assert_no_sorry hasRadialFirstTerm_of_conformal_chart
assert_no_sorry HasRadialFirstTerm.tendsto_density
assert_no_sorry HasRadialFirstTerm.density_eq_degree
assert_no_sorry HasRadialFirstTerm.degree_eq_of_density
assert_no_sorry HasRadialFirstTerm.eventually_chart_regular
assert_no_sorry HasRadialFirstTerm.injective_iff
assert_no_sorry HasRadialFirstTerm.isBranchPoint_iff
assert_no_sorry filledOrderClient

end LeanGeometryTests.IlmanenBranchPointOrder
