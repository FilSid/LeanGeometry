module

public import LeanGeometry.Ilmanen1995.AnnularIndexMass
public import LeanGeometry.Ilmanen1995.UniformLevelWindings
import LeanGeometry.Ilmanen1995.AtlasOpenMultiplicity
import LeanGeometry.Ilmanen1995.PrescribedComponentBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform mass estimate on regular components of the prescribed half-ball

Ilmanen (1995), Lemma 12, pp. 26–27. The constants are fixed before the
ambient space, the initial flow, the ball and the component.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem exists_annular_gap_threshold (K L : ℝ) :
    ∃ e > (0 : ℝ), ∀ ε ∈ Ioc 0 e,
      let a := 16 * (K * ε)
      let b := a * L
      let δ := 2 * ((a+b)^2 + b^2)
      a^2 ≤ 1/2 ∧ δ ≤ 1/2 ∧ 2 * δ * L < Real.pi := by
  let a (ε : ℝ) := 16 * (K * ε)
  let δ (ε : ℝ) := 2 * ((a ε + a ε * L)^2 + (a ε * L)^2)
  have ha : Continuous (fun ε ↦ (a ε)^2) := by unfold a; fun_prop
  have hd : Continuous δ := by unfold δ a; fun_prop
  have hg : Continuous (fun ε ↦ 2 * δ ε * L) := by fun_prop
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), (a ε)^2 < 1/2 ∧ δ ε < 1/2 ∧ 2 * δ ε * L < Real.pi :=
    (ha.continuousAt.eventually (gt_mem_nhds (by norm_num [a]))).and
      ((hd.continuousAt.eventually (gt_mem_nhds (by norm_num [δ,a]))).and
        (hg.continuousAt.eventually (gt_mem_nhds (by simpa [δ,a] using Real.pi_pos))))
  obtain ⟨u, hu, he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨u/2,half_pos hu,fun ε hε ↦ ?_⟩
  have h' := he (y := ε) (by rw [Real.dist_eq,sub_zero,abs_of_pos hε.1]; linarith [hε.2])
  exact ⟨h'.1.le,h'.2.1.le,h'.2.2⟩

/-- A common positive winding on all spherical levels of a material
component, with quadratic length and counted mass errors. -/
@[expose] public def EmbeddedShrinkerChartAtlas.HasAnnularIndexEstimate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : EmbeddedShrinkerChartAtlas E)
    (q : E) (r L C ε : ℝ) (U : Set A.manifold) : Prop :=
  ∃ κ : ℕ, 0 < κ ∧ (κ : ℝ) * Real.pi ≤ L ∧ A.regionMass U ≠ ⊤ ∧
    |(A.regionMass U).toReal - κ * Real.pi * (r / 2)^2| ≤ C * ε^2 * r^2 ∧
    ∃ δ ∈ Icc 0 (C * ε^2), ∀ s ∈ Ioo 0 (r / 2),
      ∃ (γ : ℝ → A.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
        k.natAbs = κ ∧ HasSliceWinding A.immersion (U ∩ A.immersion ⁻¹' sphere q s) q
          (sliceProjection e) s (2 * Real.pi) δ γ k

/-- Center curvature, common degree, rank-two polar coordinates and
finite mass all follow on a regular component of an admissible half-ball. -/
public theorem exists_uniform_annular_index_and_mass (D : ℝ) :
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
      ∀ x ∈ H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}), ∀ U : Opens H.atlas.manifold,
        (U : Set H.atlas.manifold) =
          connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x →
        (∀ z ∈ U, letI : ChartedSpace ℂ H.atlas.manifold := atlasChartedSpaceComplex H.atlas
          mfderiv IC IR (atlasRadialSq H.atlas q) z ≠ 0) →
        H.atlas.HasAnnularIndexEstimate q r (sliceLengthFactor D) C₁ ε U := by
  obtain ⟨K,hK,e,he,hw⟩ := exists_uniform_traversal_windings D
  let L := sliceLengthFactor D
  have hL : 0 ≤ L := by unfold L sliceLengthFactor; positivity
  obtain ⟨u,hu,hgap⟩ := exists_annular_gap_threshold K L
  let J := 2 * ((16*K + 16*K*L)^2 + (16*K*L)^2)
  let C₁ := (J + (16*K)^2) * (L+1)
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨C₁,by unfold C₁; positivity,min e u,lt_min he hu,?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r H
    h hsel hd hQ hε hε₄ hR hr hb hm x hx U hU hreg
  have haway : ball q (r / 2) \ {q} ⊆ Qᶜ := by
    intro z hz hzQ
    rw [hQ.1] at hzQ
    have hz' : z ∈ ball q r \ {q} := ⟨ball_subset_ball (half_le_self hr.1.le) hz.1,hz.2⟩
    exact hm.not_ge ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)).trans
      (le_trans hzQ (measure_mono (singleton_subset_iff.mpr hz'))))
  have hc := H.isCompact_component_radial_band haway hx U hU
  have hconn : IsConnected (U : Set H.atlas.manifold) := by
    rw [hU]
    exact isConnected_connectedComponentIn_iff.mpr hx
  have hrad (z : U) : ‖H.atlas.immersion z - q‖ ∈ Ioo 0 (r / 2) := by
    have hz := connectedComponentIn_subset _ x (hU.le z.property)
    rw [← dist_eq_norm]
    exact ⟨dist_pos.mpr hz.2, mem_ball.mp hz.1⟩
  have hwind := hw H h hsel hd hQ hε (le_min_iff.mp hε₄).1 hR hr hb hm U (by
    intro z hz w hw'
    apply hreg
    apply hU.ge
    rw [connectedComponentIn_eq (hU.le hz)]
    exact hw')
  obtain ⟨ha,hδ,hg⟩ := hgap ε ⟨hε.1,(le_min_iff.mp hε₄).2⟩
  obtain ⟨κ,hκ,hle,hf,herr,hs⟩ :=
    H.atlas.exists_annular_index_and_mass U hconn hrad hc H.finite_fiber ha hδ hg
      (fun s hs ↦ (hwind s hs).1)
  let a := 16 * (K * ε)
  let δ := 2 * ((a + a * L)^2 + (a * L)^2)
  have hscale : δ + a^2 = (J + (16*K)^2) * ε^2 := by unfold δ a J; ring
  have hu' : (δ + a^2) * (L+1) = C₁ * ε^2 := by rw [hscale]; unfold C₁; ring
  have hδ₀ : 0 ≤ δ := by unfold δ; positivity
  refine ⟨κ,hκ,hle,hf,herr.trans ?_,δ,⟨hδ₀,?_⟩,hs⟩
  · rw [← hu']
    change 2 * (δ + a^2) * (κ * Real.pi * (r / 2)^2) ≤ _
    have hle' : (κ : ℝ) * Real.pi ≤ 2*(L+1) := hle.trans (by linarith only [hL])
    linarith only [mul_le_mul_of_nonneg_right hle'
      (by positivity : 0 ≤ (δ + a^2) * r^2)]
  · rw [← hu']
    exact (le_add_of_nonneg_right (sq_nonneg a)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [hL]))

end LeanGeometry.Ilmanen1995
