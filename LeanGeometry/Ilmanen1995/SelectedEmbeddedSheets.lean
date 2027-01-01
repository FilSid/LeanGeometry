module

public import LeanGeometry.Ilmanen1995.SheetHausdorffLimits
public import LeanGeometry.Ilmanen1995.GraphDiskSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Embedded approximations of the graph disks on the chosen sequence

One material subsequence per outer ball works for every intermediate
radius and every limit label. Spatial images are allowed to overlap.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F : ℝ × M → E} {μ : ℝ → Measure M}
    {y : E} {T D : ℝ} {G : ℕ} {k t : ℕ → ℝ} {ν : ℝ → Measure E}
    {Q : Set E} {θ : E → ℝ} {f : X → E} {A : EmbeddedShrinkerChartAtlas E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem small_drift [Nontrivial E] {p : E} {r R σ C ε : ℝ}
    (hσ : σ ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε/R))
    (hb : ball p r ⊆ ball 0 R) (hε : ε ≤ 1 / (10^16 * (|C| + 1))) :
    (204800*σ*r) * (‖p‖ + 204800*σ*r) * (|C| + 1) ≤ 1/10000 := by
  have hh := norm_add_lt_of_closedBall_subset_ball (half_pos hr.1)
    ((closedBall_subset_ball (half_lt_self hr.1)).trans hb)
  have hu := mul_le_of_le_one_left hr.1.le hσ.2.le
  have hc : 0 < |C| + 1 := by positivity
  have hε' := (le_div_iff₀ (by positivity : 0 < 10^16 * (|C|+1))).mp
    (((le_div_iff₀ hR).mp hr.2).trans hε)
  have hsr : 204800*σ*r ≤ 204800*r := by linarith
  have hx : ‖p‖ + 204800*σ*r ≤ 409600*R := by linarith [norm_nonneg p]
  have hpos := hσ.1
  have hr' := hr.1
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul hsr hx (by positivity) (by positivity)) hc.le
  linarith only [hmul,hε']

/-- At all sufficiently small tolerances, every label has its own
embedded approximating portions throughout a window containing the
graph disks. Their ordinary area and their marks have the specified limits. -/
public theorem HasGraphDiskSelection.approximating_windows
    (h : HasGraphDiskSelection F μ y T D G k t ν Q θ f A) :
    ∃ (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E)
        (W : Measure (SurfaceVarifoldPoint E)),
      (∀ n, (S n).position = fun x ↦ (k n)⁻¹ • (F (T + k n ^ 2 * t n,x) - y)) ∧
      VagueMeasureTendsto (fun n ↦ (S n).curvatureEnergyMeasure) atTop Λ ∧
      VagueMeasureTendsto (fun n ↦ (S n).varifold) atTop W ∧
      Q = {p | ENNReal.ofReal (branchedConcentrationThreshold D ^ 2) ≤ Λ {p}} ∧
      HasSelectedAtlas S W ν θ Q A ∧
      ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
        ∀ ε ∈ Ioc 0 ε₀, ∀ p ∈ (ν (-1)).support, ∀ {r R : ℝ},
          0 < R → r ∈ Ioc 0 (ε/R) → ball p r ⊆ ball 0 R →
          Λ (ball p r) < ENNReal.ofReal (ε^2) →
          ball p r ⊆ Qᶜ ∧ ∃ m : ℕ, 0 < m ∧ m ≤ ⌈gaussianBallGrowthConstant * |D| + 1⌉₊ ∧
            ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
              HasUniformSheetEstimates S W θ p r (204800*σ*r) (K*ε) V ∧
              HasEmbeddedSheetApproximation S p (204800*σ*r) V ∧
              ∀ s ∈ Icc (r/4) (r/2), σ*s ≤ (204800*σ*r)/4000 ∧
                HasAtlasGraphDisks W (ν (-1)) Q θ f A p r (σ*s) (K*ε) V := by
  obtain ⟨W, Z, τ, P, d, Λ, S, _, _, _, hsel, hQ, hA, σ,hσ,K,hK,e,he,hu⟩ := h
  obtain ⟨_, _, _, hpos, hv, _, hΛ, _⟩ := hsel.1
  let C := gaussianBallGrowthConstant * D
  refine ⟨S,Λ,W,fun n ↦ (hpos n).2.2.1,hΛ,hv,hQ.1,hA,σ,hσ,K,hK,
    min e (1 / (10^16 * (|C| + 1))),lt_min he (by positivity),?_⟩
  intro ε hε p hp r R hR hr hb hm
  obtain ⟨L, hL, _⟩ := (P 0 p).property
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (lt_of_lt_of_le (show 0 < Module.finrank ℝ L by rw [hL]; norm_num) (Submodule.finrank_le L))
  obtain ⟨hq,m,h0,hN,V,hv',hD⟩ :=
    hu ⟨hε.1,hε.2.trans (min_le_left ..)⟩ p hp hR hr hb hm
  have hsmall := small_drift (C := C) hσ hR hr hb (hε.2.trans (min_le_right ..))
  refine ⟨hq,m,h0,hN,V,hv',hv'.embedded_approximation hsel hsmall,?_⟩
  intro s hs
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hs.2 hσ.1.le, mul_pos hσ.1 hr.1],hD s hs⟩

end LeanGeometry.Ilmanen1995
