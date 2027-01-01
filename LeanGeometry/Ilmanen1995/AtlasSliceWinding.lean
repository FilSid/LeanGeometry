module

public import LeanGeometry.Ilmanen1995.AnnularNormalBarrier
public import LeanGeometry.Ilmanen1995.ImmersedSliceWinding
public import LeanGeometry.Ilmanen1995.RegularSliceTraversal
import LeanGeometry.Ilmanen1995.ExcisedAtlasEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Ray counts and length on actual regular atlas levels

Ilmanen (1995), Lemma 12, pp. 26–27. The normal-height barrier controls
the entire slice. Only the tilt to the chosen plane is imposed on the
individual component. The period, traversal, and degree are constructed.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric
open scoped Manifold ContDiff

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {q : E} {s a b : ℝ}

namespace EmbeddedShrinkerChartAtlas

variable (A : EmbeddedShrinkerChartAtlas E)

/-- Each component of the level admits a smooth traversal, independent of
the choice of projection. Good projections give the stated absolute degree,
ray counts and length estimate in the same parametrization. -/
@[expose] public def HasLevelWindings (q : E) (s a : ℝ) : Prop :=
  let L := {y // atlasRadialSq A q y = s ^ 2 / 2}
  Finite (ConnectedComponents L) ∧ ∀ c : ConnectedComponents L,
    ∃ γ : ℝ → A.manifold, ContMDiff IR IP ∞ γ ∧
      Function.Periodic γ (2 * Real.pi) ∧
      BijOn γ (Ioc 0 (2 * Real.pi)) (levelComponent c) ∧
      ∀ (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (b : ℝ),
        (a + b)^2 + b^2 ≤ 1 / 2 →
        (∀ y ∈ levelComponent c,
          ‖Pᗮ.starProjection - (TauCeti.normalSubspace IP A.immersion y).starProjection‖ ≤ b) →
        ∃ k, HasSliceWinding A.immersion (levelComponent c) q (sliceProjection e) s
          (2 * Real.pi) (2 * ((a + b)^2 + b^2)) γ k

/-- Pass from radial regularity in the complex model and a normal-height
bound to integer winding information in the original real charts. -/
public theorem hasLevelWindings_of_normal_height (hs : 0 < s)
    (hK : IsCompact (A.immersion ⁻¹' sphere q s))
    (hreg : ∀ y, ‖A.immersion y - q‖ = s →
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      mfderiv IC IR (atlasRadialSq A q) y ≠ 0)
    (hn : ∀ y, ‖A.immersion y - q‖ = s → A.annularNormalHeight q y ≤ a * s) :
    A.HasLevelWindings q s a := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have hid : ContMDiff IC IP ∞ (id : A.manifold → A.manifold) := by
    have h := (@contMDiff_id_planeOfComplex A.manifold _ (atlasChartedSpaceComplex A)).2
    have he : @chartedSpacePlaneOfComplex A.manifold _ (atlasChartedSpaceComplex A) =
        (inferInstance : ChartedSpace Plane A.manifold) :=
      chartedSpacePlaneOfComplex_chartedSpaceComplexOfPlane _ _
    rw [he] at h
    exact h
  have hf : ContMDiff IP IR ∞ (atlasRadialSq A q) := by
    have hu : ContMDiff IP 𝓘(ℝ, E) ∞ (fun y ↦ A.immersion y - q) :=
      A.contMDiff_immersion.sub contMDiff_const
    exact ((contDiff_norm_sq ℝ).div_const 2).contMDiff.comp hu
  have he (y) : atlasRadialSq A q y = s ^ 2 / 2 ↔ ‖A.immersion y - q‖ = s := by
    rw [atlasRadialSq, div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact sq_eq_sq₀ (norm_nonneg _) hs.le
  have hK' : IsCompact {y | atlasRadialSq A q y = s ^ 2 / 2} := by
    have he' : {y | atlasRadialSq A q y = s ^ 2 / 2} = A.immersion ⁻¹' sphere q s := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage, mem_sphere, dist_eq_norm, he]
    rwa [he']
  have hreg' (y) (hy : atlasRadialSq A q y = s ^ 2 / 2) :
      mfderiv IP IR (atlasRadialSq A q) y ≠ 0 := by
    intro hz
    apply hreg y ((he y).mp hy)
    have h := mfderiv_comp y (hf.mdifferentiableAt (by simp)) (hid.mdifferentiableAt (by simp))
    rw [id_eq, hz] at h
    exact h.trans (by ext; simp)
  obtain ⟨hfin, hg⟩ := exists_regular_level_traversal hf hK' hreg'
  refine ⟨hfin, fun c ↦ ?_⟩
  obtain ⟨γ, hγ, hp, hi, hbij, hem⟩ := hg c
  have hr (t) : ‖A.immersion (γ t) - q‖ = s := by
    obtain ⟨y, _, hy⟩ := hem t
    rw [← hy]
    exact (he _).mp y.property
  refine ⟨γ, hγ, hp, hbij, fun P e b hb ht ↦ ?_⟩
  exact exists_hasSliceWinding_of_normal_height e A.contMDiff_immersion
    A.injective_mfderiv_immersion hγ hp Real.two_pi_pos hi hbij hs hr hb
    (fun t ↦ hn _ (hr t)) (fun t ↦ ht _ (hem t))

end EmbeddedShrinkerChartAtlas

namespace UnconditionalShrinkerAtlasData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure E} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} {θ : E → ℝ} {Q : Set E}
    {B : ℝ → ℝ} {ε₀ ε R r η : ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- With radial regularity on the punctured ball and a local curvature
bound from (23), all interior spherical levels have the winding and
length estimates. The prescribed radius is unchanged. -/
public theorem hasLevelWindings_of_radialSq_regular
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hε : ε ∈ Ioc 0 ε₀) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε / R))
    (hball : ball q r ⊆ ball 0 R)
    (hsmall : Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2))
    (hη : 0 ≤ η)
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η)
    (hreg : ∀ y : D.atlas.manifold, D.atlas.immersion y ∈ ball q (r / 2) \ {q} →
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC IR (atlasRadialSq D.atlas q) y ≠ 0)
    (hs : s ∈ Ioo 0 (r / 2)) : D.atlas.HasLevelWindings q s (16 * η) := by
  have hsub : sphere q s ⊆ ball q (r / 2) \ {q} := by
    intro y hy
    have he := mem_sphere.mp hy
    exact ⟨mem_ball.mpr (he.trans_lt hs.2), fun h ↦
      hs.1.ne ((dist_eq_zero.mpr (show y = q from h)).symm.trans he)⟩
  have haway : sphere q s ⊆ Qᶜ := by
    intro z hz hzQ
    rw [hQ.1] at hzQ
    have hm : z ∈ ball q r \ {q} :=
      ⟨ball_subset_ball (half_le_self hr.1.le) (hsub hz).1, (hsub hz).2⟩
    exact hsmall.not_ge ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)).trans
      (le_trans hzQ (measure_mono (singleton_subset_iff.mpr hm))))
  have hm (y) (hy : ‖D.atlas.immersion y - q‖ = s) :=
    hsub (mem_sphere.mpr ((dist_eq_norm _ _).trans hy))
  refine D.atlas.hasLevelWindings_of_normal_height hs.1
    (D.isCompact_preimage _ (isCompact_sphere _ _) haway) (fun y hy ↦ hreg y (hm y hy)) ?_
  intro y hy
  have hn := (D.component_radiality_and_angular_speed hQ hε hR hr hball hsmall hη hlocal y
    (fun z hz ↦ hreg z (connectedComponentIn_subset
      (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) y hz)) y
      (mem_connectedComponentIn (hm y hy))).1
  rwa [hy] at hn

end UnconditionalShrinkerAtlasData
end LeanGeometry.Ilmanen1995

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

namespace UnconditionalShrinkerAtlasData

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure E} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} {θ : E → ℝ} {Q : Set E}
    {B : ℝ → ℝ} {ε₀ ε R η : ℝ} {q : E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    [Λ.Regular] {F : ℝ × M → E} {μ : ℝ → Measure M} {y₀ : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {A : Set E} {τ : A → SurfacePlane E}
    {P₀ : ℝ → E → SurfacePlane E} {d C : ℝ}

/-- At a concentration point, regularity of every sufficiently small level
comes from the blowup theorem. Given the local curvature estimate, the
traversal exists before a plane or tilt bound is chosen. -/
public theorem exists_radius_hasLevelWindings
    (h : HasIntegralGaussianBlowup m y₀ T ν W A θ τ P₀ d)
    (hsel : HasGaussianBlowupSelection F μ y₀ T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hq : q ∈ Q) (hε : ε ∈ Ioc 0 ε₀) (hqR : ‖q‖ < R)
    (hη : 0 ≤ η)
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η) :
    ∃ δ > 0, ∀ s ∈ Ioo 0 δ, D.atlas.HasLevelWindings q s (16 * η) := by
  obtain ⟨ρ, his, _⟩ := exists_pairwise_disjoint_double_isolating_radii D hQ.2.2.2.2.1 Λ hε.1
  obtain ⟨hs, hiso, _, hm, _⟩ := his q hq
  obtain ⟨a, ha, hreg⟩ := unconditional_exists_radialSq_regular_radius_at_concentration_point
    h hsel hQ D hq hs hiso
  have hR := (norm_nonneg q).trans_lt hqR
  let r := min a (min (ε / R) (R - ‖q‖))
  have hr : 0 < r := lt_min ha.1 (lt_min (div_pos hε.1 hR) (sub_pos.mpr hqR))
  have hra : r ≤ a := min_le_left _ _
  have hre : r ≤ ε / R := (min_le_right _ _).trans (min_le_left _ _)
  have hrr : r ≤ R - ‖q‖ := (min_le_right _ _).trans (min_le_right _ _)
  have hb : ball q r ⊆ ball 0 R := by
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z q 0, dist_zero_right q]
  have hm' : Λ (ball q r \ {q}) < ENNReal.ofReal (ε^2) :=
    (measure_mono (sdiff_subset_sdiff_left (ball_subset_ball (show r ≤ 2 * ρ q by
      linarith [ha.2])))).trans_lt hm
  refine ⟨r/2, half_pos hr, fun s hs' ↦ ?_⟩
  exact D.hasLevelWindings_of_radialSq_regular hQ hε hR ⟨hr, hre⟩ hb hm' hη hlocal
    (fun z hz ↦ hreg z (sdiff_subset_sdiff_left
      (ball_subset_ball (show r/2 ≤ 2*a by linarith)) hz)) hs'

end UnconditionalShrinkerAtlasData

end LeanGeometry.Ilmanen1995
