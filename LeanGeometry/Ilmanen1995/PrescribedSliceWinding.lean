module

public import LeanGeometry.Ilmanen1995.UnitSheetWinding
public import LeanGeometry.Ilmanen1995.PrescribedUnitSheets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Parametrized winding on prescribed spherical levels

Ilmanen (1995), Lemma 12, pp. 26–27. In arbitrary codimension, exclude
long traversals using only the uniform sheet decomposition and its local
graph theorem. Radial regularity on the punctured ball and the small
center curvature estimate from (23) are the remaining geometric inputs.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform upper length factor in terms of the Gaussian area bound. -/
@[expose] public noncomputable def sliceLengthFactor (D : ℝ) : ℝ :=
  (⌈gaussianBallGrowthConstant * |D| + 1⌉₊ : ℝ) ^ 2 * (2 * Real.pi + 1)

/-- One turn count for each material component at this radius, together
with the length limit and the comparison to circumference with multiplicity.
This statement does not identify different radii. -/
@[expose] public def EmbeddedShrinkerChartAtlas.HasBoundedLevelWindings
    (A : EmbeddedShrinkerChartAtlas E) (q : E) (s K α : ℝ) : Prop :=
  let L := {y // atlasRadialSq A q y = s ^ 2 / 2}
  Finite (ConnectedComponents L) ∧ ∀ c : ConnectedComponents L,
    ∃ (γ : ℝ → A.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
      ContMDiff IR IP ∞ γ ∧ Pᗮ = TauCeti.normalSubspace IP A.immersion (γ 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖) ≤ K * s ∧
      HasSliceWinding A.immersion (levelComponent c) q (sliceProjection e) s
        (2 * Real.pi) (2 * ((16 * α + 16 * α * K)^2 + (16 * α * K)^2)) γ k

/-- Prescribed-scale control on arbitrary traversals in the regular
components. A disk component elsewhere requires no regularity. -/
public theorem exists_prescribed_slice_traversal_threshold (D : ℝ) :
    ∃ ε₄ > (0 : ℝ), ∃ α₀ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
      {Q : Set E} {q : E} {ε₀ ε R r α : ℝ} (H : UnconditionalShrinkerAtlasData M E S W ν θ Q),
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B →
      ε ∈ Ioc 0 ε₀ → ε ≤ ε₄ → 0 < R → r ∈ Ioc 0 (ε / R) →
      ball q r ⊆ ball 0 R → Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2) → α ∈ Icc 0 α₀ →
      (∀ z : H.atlas.manifold, ∀ u > 0, u * R ≤ ε →
        closedBall (H.atlas.immersion z) u ⊆ ball 0 R \ Q →
        Λ (closedBall (H.atlas.immersion z) u) < ENNReal.ofReal (ε ^ 2) →
        let i := H.atlas.chosenIdx z
        Real.sqrt (chartSecondFundamentalSq (H.atlas.G i) basis (H.atlas.sheetChart i z)) * u ≤ α) →
      ∀ U : Set H.atlas.manifold, (∀ z ∈ U,
        ∀ w ∈ connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) z,
          letI : ChartedSpace ℂ H.atlas.manifold := atlasChartedSpaceComplex H.atlas
          mfderiv IC IR (atlasRadialSq H.atlas q) w ≠ 0) →
      ∀ s ∈ Ioo 0 (r / 2),
        H.atlas.HasBoundedTraversalWindings q s (sliceLengthFactor D)
          (16 * α) (16 * α * sliceLengthFactor D) U ∧
        (U = univ → H.atlas.HasBoundedLevelWindings q s (sliceLengthFactor D) α) := by
  obtain ⟨c, hc, B₀, hB₀, e, he, hsheet⟩ := exists_uniform_sheet_estimates D
  let N := ⌈gaussianBallGrowthConstant * |D| + 1⌉₊
  let K := sliceLengthFactor D
  have hK : 0 ≤ K := by unfold K sliceLengthFactor; positivity
  have hc0 := hc.1
  refine ⟨min e ((1/2) / B₀), lt_min he (div_pos (by norm_num) hB₀), c / (100000000 * (1 + K)), by positivity, ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r α H h hsel hd hQ
    hε hε₄ hR hr hball hsmall hα hlocal U hreg s hs
  have hW : surfaceVarifoldMass W = ν (-1) := h.2.2.2.1
  have hs0 := hs.1
  have hα0 := hα.1
  have he' := hε₄.trans (min_le_left _ _)
  have hB : B₀ * ε ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hB₀).mp (hε₄.trans (min_le_right _ _))
  have haway : ball q r \ {q} ⊆ Qᶜ := by
    intro z hz hzQ
    rw [hQ.1] at hzQ
    exact hsmall.not_ge ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)).trans
      (le_trans hzQ (measure_mono (singleton_subset_iff.mpr hz))))
  have hsub : sphere q s ⊆ ball q (r/2) \ {q} := by
    intro z hz
    have heq := mem_sphere.mp hz
    exact ⟨mem_ball.mpr (heq.trans_lt hs.2), fun h' ↦
      hs.1.ne ((dist_eq_zero.mpr (show z = q from h')).symm.trans heq)⟩
  have hcomp := H.isCompact_preimage _ (isCompact_sphere q s)
    (hsub.trans ((sdiff_subset_sdiff_left
      (ball_subset_ball (half_le_self hr.1.le))).trans haway))
  have hhalf : s/2 * R ≤ ε :=
    (le_div_iff₀ hR).mp ((by linarith [hs.2] : s/2 ≤ r).trans hr.2)
  have hball' (p : E) (hp : ‖p - q‖ = s) : closedBall p (s/2) ⊆ ball q r \ {q} := by
    intro z hz
    have hdz := mem_closedBall.mp hz
    have heq : dist p q = s := (dist_eq_norm _ _).trans hp
    constructor
    · rw [mem_ball]
      linarith [dist_triangle z p q, hs.2]
    · rintro (h' : z = q)
      rw [h', dist_comm, heq] at hdz
      linarith
  have hballQ (p) (hp : ‖p - q‖ = s) : closedBall p (s/2) ⊆ ball 0 R \ Q :=
    fun _ hz ↦ ⟨hball (hball' p hp hz).1, haway (hball' p hp hz)⟩
  have hnormal (z) (hzu : z ∈ U) (hz : ‖H.atlas.immersion z - q‖ = s) :
      H.atlas.annularNormalHeight q z ≤ 16 * α * s := by
    have hm := hsub (mem_sphere.mpr ((dist_eq_norm _ _).trans hz))
    have hn := (H.component_radiality_and_angular_speed hQ hε hR hr hball hsmall
      hα0 hlocal z (hreg z hzu) z (mem_connectedComponentIn hm)).1
    rwa [hz] at hn
  have hcurv (z) (hz : ‖H.atlas.immersion z - q‖ = s) :
      let i := H.atlas.chosenIdx z
      Real.sqrt (chartSecondFundamentalSq (H.atlas.G i) basis (H.atlas.sheetChart i z)) ≤
        2 * α / s := by
    have hh := hlocal z (s/2) (half_pos hs0) hhalf (hballQ _ hz)
      ((measure_mono (hball' _ hz)).trans_lt hsmall)
    dsimp only at hh ⊢
    rw [le_div_iff₀ hs0]
    linarith only [hh]
  have hb : 8 * (2 * α / s) * (K * s) = 16 * α * K := by field_simp; ring
  have ha := (le_div_iff₀ (by positivity : 0 < 100000000 * (1 + K))).mp hα.2
  have hthin : 16 * α + 8 * (2 * α / s) * (K * s) ≤ 1 / 8 := by
    rw [hb]
    linarith only [ha, hc.2]
  have hwin (z) (hz : ‖H.atlas.immersion z - q‖ = s) :
      let p := H.atlas.immersion z
      ∃ (r' w δ : ℝ) (m : ℕ) (V : Fin m → Measure (SurfaceVarifoldPoint E)),
        m ≤ N ∧ HasUniformSheetEstimates S W θ p w r' δ V ∧ 0 < w ∧ δ ≤ 1/2 ∧
          4 * ((16 * α + 8 * (2 * α / s) * (K * s)) * s) < r' / 102400 / 2 := by
    intro p
    have hp : p ∈ (ν (-1)).support := (show p ∈ (ν (-1)).support \ Q by
      rw [← H.range_eq]; exact ⟨z, rfl⟩).1
    have hsl := half_pos hs0
    have hsub' := ball_subset_closedBall.trans (hball' p hz)
    obtain ⟨m, _, hm, V, hV⟩ := hsheet h hsel hd ⟨hε.1, he'⟩ p hp hsl hhalf
      (hsub'.trans (sdiff_subset.trans hball)) ((measure_mono hsub').trans_lt hsmall)
    refine ⟨c * (s/2), s/2, B₀*ε, m, V, hm, hV, hsl, hB, ?_⟩
    rw [hb]
    linarith only [mul_le_mul_of_nonneg_right ha hs0.le, mul_pos hc0 hs0]
  have htrav := H.hasBoundedTraversalWindings_of_unit_sheets (N := N) (K := K) U
    hW hs0 (by positivity : 0 ≤ 16 * α) hnormal (by positivity : 0 ≤ 2 * α / s) hcurv
    le_rfl hthin hwin
  rw [hb] at htrav
  refine ⟨htrav, fun hu ↦ ?_⟩
  have H' := H.exists_winding_of_unit_sheets (N := N) (K := K) hW hs0 hcomp
    (by positivity : 0 ≤ 16 * α) (fun z ↦ hnormal z (hu.symm ▸ mem_univ z)) (by positivity : 0 ≤ 2 * α / s) hcurv
    le_rfl hthin hwin
  dsimp only at H'
  rw [hb] at H'
  exact H'

/-- The thresholds are independent of the center and radius. For every
admissible ball with regular punctured half-ball, each interior level has
finite material components with bounded winding lengths. The input `α`
is the scale-invariant cost of the center estimate, not a length or tilt. -/
public theorem exists_prescribed_slice_winding_threshold (D : ℝ) :
    ∃ ε₄ > (0 : ℝ), ∃ α₀ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
      {Q : Set E} {q : E} {ε₀ ε R r α : ℝ} (H : UnconditionalShrinkerAtlasData M E S W ν θ Q),
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B →
      ε ∈ Ioc 0 ε₀ → ε ≤ ε₄ → 0 < R → r ∈ Ioc 0 (ε / R) →
      ball q r ⊆ ball 0 R → Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2) → α ∈ Icc 0 α₀ →
      (∀ z : H.atlas.manifold, ∀ u > 0, u * R ≤ ε →
        closedBall (H.atlas.immersion z) u ⊆ ball 0 R \ Q →
        Λ (closedBall (H.atlas.immersion z) u) < ENNReal.ofReal (ε ^ 2) →
        let i := H.atlas.chosenIdx z
        Real.sqrt (chartSecondFundamentalSq (H.atlas.G i) basis (H.atlas.sheetChart i z)) * u ≤ α) →
      (∀ z : H.atlas.manifold, H.atlas.immersion z ∈ ball q (r / 2) \ {q} →
        letI : ChartedSpace ℂ H.atlas.manifold := atlasChartedSpaceComplex H.atlas
        mfderiv IC IR (atlasRadialSq H.atlas q) z ≠ 0) →
      ∀ s ∈ Ioo 0 (r / 2), H.atlas.HasBoundedLevelWindings q s (sliceLengthFactor D) α := by
  obtain ⟨e, he, a, ha, htrav⟩ :=
    exists_prescribed_slice_traversal_threshold D
  refine ⟨e, he, a, ha, ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r α H h hsel hd hQ
    hε hε₄ hR hr hball hsmall hα hlocal hreg s hs
  exact (htrav H h hsel hd hQ hε hε₄ hR hr hball hsmall hα hlocal univ
    (fun z _ w hw ↦ hreg w (connectedComponentIn_subset _ z hw)) s hs).2 rfl

end LeanGeometry.Ilmanen1995
