module

public import LeanGeometry.Ilmanen1995.UniformSheetGraphs
public import LeanGeometry.Ilmanen1995.SheetOffsetDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Graph disks at the common radius in (23)

One selected family works for every inner scale between one quarter and
one half of the prescribed outer radius. Even a sheet missing the center
is a single open disk when it meets the common ball.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {ν : Measure E}
    {p : E} {r s t δ : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- Exact marked decomposition on the indicated ball with a graph disk
through every point of every active support. The domain is open and convex,
and the homeomorphism to the support is the actual graph map. -/
@[expose] public def HasConcentricGraphDisks (W : Measure (SurfaceVarifoldPoint E))
    (p : E) (r t δ : ℝ) {m : ℕ} (V : Fin m → Measure (SurfaceVarifoldPoint E)) : Prop :=
  let U := ball p t
  W.restrict (Prod.fst ⁻¹' U) = ∑ j, (V j).restrict (Prod.fst ⁻¹' U) ∧
  (surfaceVarifoldMass W).support ∩ U = ⋃ j, (surfaceVarifoldMass (V j)).support ∩ U ∧
  ∀ j, ∀ q ∈ (surfaceVarifoldMass (V j)).support ∩ U,
    ∃ (L : Submodule ℝ E) (H : L → E) (Ω : Set L),
      Module.finrank ℝ L = 2 ∧ H 0 = 0 ∧ fderiv ℝ H 0 = 0 ∧
      IsOpen Ω ∧ 0 ∈ Ω ∧ Convex ℝ Ω ∧
      (fun a : L ↦ q + (a : E) + H a) '' Ω = (surfaceVarifoldMass (V j)).support ∩ U ∧
      ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
      (∃ e : Ω ≃ₜ ↥((surfaceVarifoldMass (V j)).support ∩ U),
        ∀ a : Ω, (e a : E) = q + (a.val : E) + H a) ∧
      Nonempty (↥((surfaceVarifoldMass (V j)).support ∩ U) ≃ₜ
        ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      BddAbove (range fun x : Ω ↦ ‖H x‖) ∧
      BddAbove (range fun x : Ω ↦ ‖fderiv ℝ H x‖) ∧
      BddAbove (range fun x : Ω ↦ ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ∧
      (⨆ x : Ω, ‖H x‖) / r + (⨆ x : Ω, ‖fderiv ℝ H x‖) +
        r * (⨆ x : Ω, ‖fderiv ℝ H x‖) ^ 2 +
        r * (⨆ x : Ω, ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x)) ≤ δ

/-- At small tolerance the offset ball has convex inverse image in the
tangent plane at any of its points. -/
public theorem HasUniformSheetEstimates.disks
    (h : HasUniformSheetEstimates S W θ p r s δ V) (hs : s ≤ r)
    (hδ : δ ≤ 1 / 2) (ht : t ∈ Ioc (0:ℝ) (s/409600)) :
    HasConcentricGraphDisks W p r t δ V := by
  have hc := h.1.mono ht.1 (by linarith [ht.1, ht.2]) le_rfl
  have hr := h.1.1.trans_le hs
  refine ⟨hc.2.1.restrict, ?_, ?_⟩
  · ext z
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hz, hu⟩
      obtain ⟨j, hj⟩ := (hc.2.2.2 z hu).1.mp hz
      exact ⟨j, hj, hu⟩
    · exact fun ⟨j, hj, hu⟩ ↦ ⟨hc.2.1.support_subset j hj, hu⟩
  intro j q hq
  obtain ⟨L, H, hg⟩ := (h.2.2 j).2 q
    ⟨hq.1, ball_subset_ball (by linarith [ht.1, ht.2] : t ≤ s/32) hq.2⟩
  obtain ⟨Ω, ho, hz, _, _, hcv, _, _, _, hi, hd, hn, hb, he, hD⟩ :=
    hg.offset_disk hδ hr hq.2 (by linarith [ht.1, ht.2]) (by linarith [ht.2])
  exact ⟨L, H, Ω, hg.1, hg.2.1, hg.2.2.1, ho, hz, hcv, hi, hd, hn, he, hD,
    graph_bddAbove_and_ciSup_le_of_fourPoint_le ⟨0, hz⟩ hr hb⟩

variable [BorelSpace E] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [Nonempty M]

/-- The scales in (22)–(23) with a linear error. For every admissible
outer ball one family of marked limits works for all `s ∈ [r/4, r/2]`.
Their disk descriptions use the original normalization `r` on `ball p (σ*s)`. -/
public theorem exists_uniform_graph_disks (D : ℝ) :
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
        0 < R → r ∈ Ioc 0 (ε/R) → ball p r ⊆ ball 0 R →
        Λ (ball p r) < ENNReal.ofReal (ε^2) →
        ∃ m : ℕ, 0 < m ∧ m ≤ ⌈gaussianBallGrowthConstant * |D| + 1⌉₊ ∧
          ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
            HasUniformSheetEstimates S W θ p r (204800*σ*r) (K*ε) V ∧
            ∀ s ∈ Icc (r/4) (r/2), HasConcentricGraphDisks W p r (σ*s) (K*ε) V := by
  obtain ⟨c, hc, K, hK, e, he, hu⟩ := exists_uniform_sheet_estimates D
  have hc' := hc.1
  refine ⟨c/204800, ⟨by positivity, by linarith [hc.2]⟩, K, hK, min e (1/2/K),
    lt_min he (by positivity), ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ _ C B h hsel hd ε hε p hp r R hR hr hb hΛ
  obtain ⟨m, hm, hN, V, hv⟩ := hu h hsel hd ⟨hε.1, hε.2.trans (min_le_left ..)⟩ p hp
    hr.1 ((le_div_iff₀ hR).mp hr.2) hb hΛ
  have hδ := (le_div_iff₀' hK).mp (hε.2.trans (min_le_right ..))
  rw [show 204800 * (c/204800) = c by ring]
  refine ⟨m, hm, hN, V, hv, ?_⟩
  intro s hs
  have hs' := (div_pos hr.1 (by norm_num : (0:ℝ) < 4)).trans_le hs.1
  exact hv.disks (mul_le_of_le_one_left hr.1.le hc.2.le) hδ
    ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hs.2 hc'.le]⟩

end LeanGeometry.Ilmanen1995
