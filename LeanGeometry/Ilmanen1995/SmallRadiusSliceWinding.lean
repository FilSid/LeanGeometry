module

public import LeanGeometry.Ilmanen1995.PrescribedSliceWinding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

/-- The signed index of a regular traversal is uniformly bounded by the
length factor once its relative length error is at most one half. -/
public theorem HasSliceWinding.natAbs_mul_pi_le
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : X → E} {U : Set X} {q : E} {Z : E →L[ℝ] ℂ}
    {s T δ K : ℝ} {γ : ℝ → X} {k : ℤ} (h : HasSliceWinding F U q Z s T δ γ k)
    (hs : 0 < s) (hδ : δ ≤ 1 / 2)
    (hl : (∫ t in (0 : ℝ)..T, ‖deriv (F ∘ γ) t‖) ≤ K * s) :
    (k.natAbs : ℝ) * Real.pi ≤ K := by
  apply le_of_mul_le_mul_right _ hs
  have hb := mul_le_mul_of_nonneg_right hδ
    (by positivity : 0 ≤ s * (k.natAbs * (2 * Real.pi)))
  linarith only [hb, hl, (abs_le.mp h.length).1]

/-- For a concentration point the regularity requirement is discharged
at all sufficiently small scales by the existing blowup theorem.
Only the local curvature estimate of (23) remains a geometric input. -/
public theorem exists_small_radius_bounded_level_windings (D : ℝ) :
    ∃ ε₄ > (0 : ℝ), ∃ α₀ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
      {Q : Set E} {q : E} {ε₀ ε R α : ℝ} (H : UnconditionalShrinkerAtlasData M E S W ν θ Q),
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B →
      q ∈ Q → ‖q‖ < R → ε ∈ Ioc 0 ε₀ → ε ≤ ε₄ → α ∈ Icc 0 α₀ →
      (∀ z : H.atlas.manifold, ∀ u > 0, u * R ≤ ε →
        closedBall (H.atlas.immersion z) u ⊆ ball 0 R \ Q →
        Λ (closedBall (H.atlas.immersion z) u) < ENNReal.ofReal (ε ^ 2) →
        let i := H.atlas.chosenIdx z
        Real.sqrt (chartSecondFundamentalSq (H.atlas.G i) basis (H.atlas.sheetChart i z)) * u ≤ α) →
      ∃ r > 0, ∀ s ∈ Ioo 0 r, H.atlas.HasBoundedLevelWindings q s (sliceLengthFactor D) α := by
  obtain ⟨ε₄, hε₄, α₀, hα₀, hw⟩ :=
    exists_prescribed_slice_winding_threshold D
  refine ⟨ε₄, hε₄, α₀, hα₀, ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R α H h hsel hd hQ
    hq hqR hε he hα hlocal
  obtain ⟨b, his, _⟩ := exists_pairwise_disjoint_double_isolating_radii H hQ.2.2.2.2.1 Λ hε.1
  obtain ⟨hs, hiso, _, hm, _⟩ := his q hq
  obtain ⟨a, ha, hreg⟩ := unconditional_exists_radialSq_regular_radius_at_concentration_point
    h hsel hQ H hq hs hiso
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
    (measure_mono (sdiff_subset_sdiff_left (ball_subset_ball (show r ≤ 2 * b q by
      linarith [ha.2])))).trans_lt hm
  refine ⟨r/2, half_pos hr, hw H h hsel hd hQ hε he hR ⟨hr, hre⟩ hb hm' hα hlocal ?_⟩
  exact fun z hz ↦ hreg z (sdiff_subset_sdiff_left
    (ball_subset_ball (show r/2 ≤ 2*a by linarith)) hz)

end LeanGeometry.Ilmanen1995
