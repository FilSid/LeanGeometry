module

public import LeanGeometry.Ilmanen1995.PrescribedUnitSheets
public import LeanGeometry.Ilmanen1995.SheetGraphEstimate
public import LeanGeometry.Ilmanen1995.AtlasComponentCurvature
import LeanGeometry.Ilmanen1995.PlaneSheetGraphEstimate
import LeanGeometry.Ilmanen1995.PlaneSheetImprovement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform interior estimates on the balls of Ilmanen (1995), (22)–(23)

The open input ball is used at half radius for upper semicontinuity of
curvature energy. The marked sheets, their tangent graphs and their
curvature estimates all come from one family at one fixed fraction of the
input radius. The estimates use the original radius as normalization.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]

/-- The full unit sheets live on radius `s`. At every supported point
of every sheet in the inner ball, the graph covers its whole indicated
neighborhood. The outer radius `r` normalizes all four graph bounds. -/
@[expose] public def HasUniformSheetEstimates (S : ℕ → ProperImmersedSurfaceSlice M E)
    (W : Measure (SurfaceVarifoldPoint E)) (θ : E → ℝ) (p : E) (r s δ : ℝ)
    {m : ℕ} (V : Fin m → Measure (SurfaceVarifoldPoint E)) : Prop :=
  HasLocalUnitSheets W θ p s (1/10^14) V ∧ HasMaterialSheetLimits S p s V ∧
    ∀ j, (∀ q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/16),
      r * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support q ≤ δ) ∧
    ∀ q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/32),
      ∃ (L : Submodule ℝ E) (H : L → E),
        HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support q L H r (s/102400) δ

variable {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {ν : ℝ → Measure E}
    {p : E} {r s δ : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

omit [BorelSpace M] [BorelSpace E] in
/-- Each active sheet has a single graph for its entire intersection with
a smaller concentric ball. Its center is allowed to differ from `p`. -/
public theorem HasUniformSheetEstimates.active_graph
    (h : HasUniformSheetEstimates S W θ p r s δ V) (j : Fin m)
    (ha : ((surfaceVarifoldMass (V j)).support ∩ ball p (s/204800)).Nonempty) :
    ∃ q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/204800),
      ∃ (L : Submodule ℝ E) (H : L → E),
        HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support q L H r (s/102400) δ ∧
        ball p (s/204800) ⊆ ball q (s/102400) := by
  obtain ⟨q, hq⟩ := ha
  obtain ⟨L, H, hgraph⟩ := (h.2.2 j).2 q
    ⟨hq.1, ball_subset_ball (by linarith [h.1.1] : s/204800 ≤ s/32) hq.2⟩
  refine ⟨q, hq, L, H, hgraph, fun x hx ↦ mem_ball.mpr ?_⟩
  linarith [mem_ball.mp hx, mem_ball.mp hq.2, dist_triangle x p q, dist_comm q p]

/-- A single application controls all the chart lifts of each point
in the inner ball, including all branches at a crossing. -/
public theorem HasUniformSheetEstimates.chosen_curvature
    (h : HasUniformSheetEstimates S W θ p r s δ V)
    {Q A : Set E} {τ : A → SurfacePlane E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hW : surfaceVarifoldMass W = ν (-1)) (hg : HasSurfaceTangentGraph W A θ τ)
    (hr : 0 < r) (y : D.atlas.manifold) (hy : D.atlas.immersion y ∈ ball p (s/16)) :
    let i := D.atlas.chosenIdx y
    Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * r ≤
      2 * δ := by
  have hs := h.1.1
  have ht : 0 < s/2 := half_pos hs
  have hsub : ball (D.atlas.immersion y) (s/2) ⊆ ball p s := by
    intro z hz
    exact mem_ball.mpr (by linarith [mem_ball.mp hy, mem_ball.mp hz,
                 dist_triangle z (D.atlas.immersion y) p])
  have hu := hsub (mem_ball_self ht)
  have hk := D.chosen_curvature_le_of_cover y (V := V) (U := ball p s) (K := s/2 * (δ/r))
    ht hW (fun z hz ↦ (h.1.2.2.2 z (hsub hz.2)).1.mp hz.1)
    (fun j hj ↦ h.1.smooth_graph hg j ⟨hj, hu⟩)
    (fun j hj ↦ mul_le_mul_of_nonneg_left
      ((le_div_iff₀' hr).mpr ((h.2.2 j).1 _ ⟨hj, hy⟩)) ht.le)
  dsimp only at hk ⊢
  rw [← le_div_iff₀ hr, mul_div_assoc]
  exact (mul_le_mul_iff_left₀ ht).mp (by linarith only [hk])

section
variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    {q : E} {ε : ℝ} {A : Set E} {τ : A → SurfacePlane E}
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {ν₀ Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}

/-- The whole sheet in the stated interior ball is represented in tangent
coordinates, with all four estimates normalized at any outer scale up
to one. -/
public theorem HasLocalUnitSheets.improved_plane_graph_estimate
    (hc : HasLocalUnitSheets W θ p s (1/10^14) V) (hg : HasSurfaceTangentGraph W A θ τ)
    (hm : HasMaterialSheetLimits S p s V)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W ν₀ Λ C B)
    (j : Fin m) (hε : ε ∈ Ioc 0 (1/10^14 : ℝ))
    (hsmall : s * (‖p‖ + s) ≤ ε) (hΛ : Λ (closedBall p s) < ENNReal.ofReal (ε^2))
    (hq : q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/32)) (hr : r ∈ Icc s 1) :
    ∃ (L : Submodule ℝ E) (H : L → E), HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support
      q L H r (s / 102400) ((3 + 8192 * (r / s)) * 67108864 * ε) :=
  hc.plane_graph_estimate_of_curvatures hg j hε
    (hc.intrinsic_plane_curvature_le hg (by norm_num) j hsmall (by linarith [hε.2])
      (by norm_num) le_rfl (by linarith only [hε.2, pow_le_pow_left₀ hε.1.le hε.2 2]))
    (hc.improved_intrinsic_plane_curvature_le hg hm hsel j hε hsmall hΛ) hq hr

end

set_option maxHeartbeats 800000 in
/-- At every scale satisfying (22), the same constants and the same
selected family give the whole graph, linear curvature and material limit
estimates. Neither the point nor the ambient ball enters the constants. -/
public theorem exists_uniform_sheet_estimates (D : ℝ) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ},
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₀ → ∀ p ∈ (ν (-1)).support, ∀ {r R : ℝ},
        0 < r → r * R ≤ ε → ball p r ⊆ ball 0 R →
        Λ (ball p r) < ENNReal.ofReal (ε^2) →
        ∃ m : ℕ, 0 < m ∧ m ≤ ⌈gaussianBallGrowthConstant * |D| + 1⌉₊ ∧
          ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
            HasUniformSheetEstimates S W θ p r (σ*r) (K*ε) V := by
  obtain ⟨c, hc, e, he, hpre⟩ :=
    exists_prescribed_unit_sheet_threshold_with_limits D
      (by norm_num : (0:ℝ) < 1/10^14)
  let σ := c/2
  have hσ : 0 < σ := half_pos hc.1
  let K := (3 + 8192 * (1/σ)) * 67108864
  have hK : 0 < K := by unfold K; positivity
  refine ⟨σ, ⟨hσ, by unfold σ; linarith [hc.2]⟩, K, hK, min e (1/10^14),
    lt_min he (by norm_num), ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ _ C B h hsel hd ε hε p hp r R hr hsize hb hΛ
  obtain ⟨L, hL, _⟩ := (P 0 p).property
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (lt_of_lt_of_le (show 0 < Module.finrank ℝ L by rw [hL]; norm_num) (Submodule.finrank_le L))
  have hεe := hε.2.trans (min_le_left ..)
  have hε' : ε ∈ Ioc (0:ℝ) (1/10^14) := ⟨hε.1, hε.2.trans (min_le_right ..)⟩
  have hhalf := half_pos hr
  have hcl := closedBall_subset_ball (x := p) (half_lt_self hr)
  have hnorm := norm_add_lt_of_closedBall_subset_ball hhalf (hcl.trans hb)
  have hR : 0 < R := by linarith [norm_nonneg p]
  have hsmall : r/2 * (‖p‖ + r/2) ≤ ε :=
    (mul_le_mul (half_le_self hr.le) hnorm.le (by positivity) hr.le).trans hsize
  have hr1 : r ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hnorm.le hr.le
    nlinarith [hε'.2, mul_nonneg hr.le (norm_nonneg p)]
  obtain ⟨m, hm, hN, V, hv, hl⟩ := hpre h hsel hd p hp hhalf (hsmall.trans hεe)
    ((measure_mono hcl).trans_lt (hΛ.trans_le
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hεe 2))))
  rw [show c * (r/2) = σ*r by unfold σ; ring] at hv hl
  have hs : σ*r ≤ r/2 := by unfold σ; nlinarith [hc.2]
  have hs' : σ*r * (‖p‖ + σ*r) ≤ ε :=
    (mul_le_mul hs (add_le_add_right hs _) (by positivity) hhalf.le).trans hsmall
  have hΛ' := (measure_mono ((closedBall_subset_closedBall hs).trans hcl)).trans_lt hΛ
  have hg := h.2.2.2.2.1
  refine ⟨m, hm, hN, V, hv, hl, fun j ↦ ⟨?_, ?_⟩⟩
  · intro q hq
    have hk := hv.improved_intrinsic_plane_curvature_le hg hl hsel j hε' hs' hΛ' q hq
    rw [mul_assoc] at hk
    refine (mul_le_mul_iff_right₀ hσ).mp (hk.trans ?_)
    have hcoef : 137438953472 ≤ σ*K := by
      unfold K
      field_simp
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hε.1.le
  · intro q hq
    have ht := hv.improved_plane_graph_estimate hg hl hsel j hε' hs' hΛ' hq
      (show r ∈ Icc (σ*r) 1 from ⟨hs.trans (half_le_self hr.le), hr1⟩)
    rw [show r / (σ*r) = 1/σ by field_simp] at ht
    exact ht

end LeanGeometry.Ilmanen1995
