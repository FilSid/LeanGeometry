module

public import LeanGeometry.Ilmanen1995.GraphDiskSelection

/-! # Combining (22) and (23) on compact sets

Every compact set of centers below the requested atom budget has a
uniform radius. No common threshold smaller than the actual atoms on
the compact set is implicitly assumed.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F : ℝ × M → E} {μ : ℝ → Measure M}
    {y : E} {T D : ℝ} {G : ℕ} {k t : ℕ → ℝ} {ν : ℝ → Measure E}
    {Q : Set E} {θ : E → ℝ} {f : X → E} {A : EmbeddedShrinkerChartAtlas E}

/-- The original blown-up material maps have a common curvature budget
on the compact set for all sufficiently large indices. The estimates on
the same limit atlas work at every smaller positive radius. -/
public theorem HasGraphDiskSelection.compact_windows
    (h : HasGraphDiskSelection F μ y T D G k t ν Q θ f A) :
    ∃ (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E)
        (W : Measure (SurfaceVarifoldPoint E)),
      (∀ n, (S n).position = fun x ↦ (k n)⁻¹ • (F (T + k n ^ 2 * t n,x) - y)) ∧
      VagueMeasureTendsto (fun n ↦ (S n).curvatureEnergyMeasure) atTop Λ ∧
      VagueMeasureTendsto (fun n ↦ (S n).varifold) atTop W ∧
      Q = {p | ENNReal.ofReal (branchedConcentrationThreshold D ^ 2) ≤ Λ {p}} ∧
      ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
        ∀ ε ∈ Ioc 0 ε₀, ∀ R > 0, ∀ L : Set E, IsCompact L → L ⊆ ball 0 R →
        (∀ p ∈ L, Λ {p} < ENNReal.ofReal (ε^2)) →
        ∃ u ∈ Ioc 0 (ε/R), ∃ a < ENNReal.ofReal (ε^2),
          (∀ᶠ n in atTop, ∀ p ∈ L, (S n).curvatureEnergyMeasure (closedBall p u) < a) ∧
          (∀ p ∈ L, Λ (closedBall p u) < a) ∧
          ∀ p ∈ L ∩ (ν (-1)).support, ∀ r ∈ Ioc 0 u,
            ball p r ⊆ Qᶜ ∧ ∃ m : ℕ, 0 < m ∧ m ≤ ⌈gaussianBallGrowthConstant * |D| + 1⌉₊ ∧
              ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
                HasUniformSheetEstimates S W θ p r (204800*σ*r) (K*ε) V ∧
                ∀ s ∈ Icc (r/4) (r/2), HasAtlasGraphDisks W (ν (-1)) Q θ f A p r (σ*s) (K*ε) V := by
  obtain ⟨W, Z, τ, P, d, Λ, S, _, _, _, hsel, hQ, _, σ,hσ,K,hK,e,he,hu⟩ := h
  obtain ⟨_, _, _, hpos, hv, _, hΛ, _⟩ := hsel.1
  refine ⟨S,Λ,W,fun n ↦ (hpos n).2.2.1,hΛ,hv,hQ.1,σ,hσ,K,hK,e,he,?_⟩
  intro ε hε R hR L hL hsub hsmall
  obtain ⟨Q', hQ', _⟩ := hsel.2.2.2.2 ε hε.1
  have hL' : L ⊆ ball 0 R \ Q' := by
    rw [hQ'.1]
    exact fun p hp ↦ ⟨hsub hp, (hsmall p hp).not_ge⟩
  obtain ⟨u,hu₀,huR,a,ha,hball,hevent⟩ := hQ'.2.2.2.2.2.2 R hR L hL hL'
  refine ⟨u,⟨hu₀,huR⟩,a,ha,hevent,fun p hp ↦ (hball p hp).2,?_⟩
  intro p hp r hr
  have hb : ball p r ⊆ closedBall p u := (ball_subset_ball hr.2).trans ball_subset_closedBall
  exact hu hε p hp.2 hR ⟨hr.1,hr.2.trans huR⟩ (hb.trans ((hball p hp.1).1.trans sdiff_subset))
    ((measure_mono hb).trans_lt ((hball p hp.1).2.trans ha))

end LeanGeometry.Ilmanen1995
