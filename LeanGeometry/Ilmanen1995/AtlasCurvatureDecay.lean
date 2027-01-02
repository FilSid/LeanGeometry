module

public import LeanGeometry.Ilmanen1995.UniformSheetEstimates
import LeanGeometry.Ilmanen1995.AnnularEndDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The prescribed-radius atlas bound and decay at a puncture

The pointwise limit is taken along the immersion. It is uniform over all
sheets approaching the puncture, without choosing a parametrization of an
end or assuming that the point is a regular value of the radius.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold ENNReal
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]

/-- The local curvature estimate in the closed-ball form used by the
annular normal barrier and the slice winding theorem. -/
public theorem exists_prescribed_atlas_curvature_threshold (D : ℝ) :
    ∃ K > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {x : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ},
      HasIntegralGaussianBlowup μ x T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ x T k t S W (ν (-1)) Λ C B → d ≤ D →
      ∀ {Q : Set E} (D' : UnconditionalShrinkerAtlasData M E S W ν θ Q) {ε : ℝ},
      ε ∈ Ioc 0 ε₀ → ∀ {R : ℝ}, ∀ y : D'.atlas.manifold, ∀ s > 0, s * R ≤ ε →
        closedBall (D'.atlas.immersion y) s ⊆ ball 0 R \ Q →
        Λ (closedBall (D'.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
        let i := D'.atlas.chosenIdx y
        Real.sqrt (chartSecondFundamentalSq (D'.atlas.G i) basis (D'.atlas.sheetChart i y)) * s ≤
          K * ε := by
  obtain ⟨σ, _, K, hK, ε₀, he, hu⟩ := exists_uniform_sheet_estimates D
  refine ⟨2*K, by positivity, ε₀, he, ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν x T d W A θ τ P F ρ k t S Λ _ C B h hsel hd Q D' ε hε R y s hs hsize hb hΛ
  have hp := (show D'.atlas.immersion y ∈ (ν (-1)).support \ Q by
    rw [← D'.range_eq]
    exact mem_range_self y).1
  obtain ⟨_, _, _, _, hv⟩ := hu h hsel hd hε _ hp hs hsize
    (ball_subset_closedBall.trans (hb.trans sdiff_subset))
    ((measure_mono ball_subset_closedBall).trans_lt hΛ)
  rw [mul_assoc]
  exact hv.chosen_curvature D' h.2.2.2.1 h.2.2.2.2.1 hs y
    (mem_ball_self (div_pos hv.1.1 (by norm_num)))

variable {μ ν : ℝ → Measure E} {x : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
    {A Q : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}

/-- The open ball centered at the image point and tangent to the puncture
omits its atom. Thus scaled curvature tends to zero even if the atom is
large. The limit includes all preimages over the deleted neighborhood. -/
public theorem UnconditionalShrinkerAtlasData.tendsto_scaled_chosen_curvature
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup μ x T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F ρ x T k t S W (ν (-1)) Λ C B) (q : E) :
    Tendsto (fun y : D.atlas.manifold ↦
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) *
        ‖D.atlas.immersion y - q‖) (comap D.atlas.immersion (𝓝[≠] q)) (𝓝 0) := by
  obtain ⟨σ, _, K, hK, ε₀, he, hu⟩ := exists_uniform_sheet_estimates d
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  let ε := min ε₀ (δ / (4*K))
  have hε : 0 < ε := lt_min he (by positivity)
  have hbound : 2 * (K * ε) < δ := by
    have hk : ε ≤ δ / (4*K) := min_le_right ..
    linarith [(le_div_iff₀ (by positivity : 0 < 4*K)).mp hk]
  let R := ‖q‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hmass := (tendsto_measure_puncturedBall_zero Λ q).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)))
  obtain ⟨a, ha, ha₀, ha'⟩ :=
    (hmass.and (Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hε hR)))).exists
  refine mem_comap.mpr ⟨ball q (a/2) ∩ {q}ᶜ,
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos ha₀))) self_mem_nhdsWithin, ?_⟩
  intro y hy
  let p := D.atlas.immersion y
  let r := ‖p - q‖
  have hdist : dist p q = r := dist_eq_norm _ _
  have hr : 0 < r := hdist ▸ dist_pos.mpr (show p ≠ q from hy.2)
  have hr' : r < a/2 := hdist ▸ mem_ball.mp hy.1
  have hb : ball p r ⊆ ball q a \ {q} := by
    intro z hz
    refine ⟨mem_ball.mpr (by linarith [mem_ball.mp hz, dist_triangle z p q]), ?_⟩
    rintro (heq : z = q)
    have := mem_ball.mp hz
    rw [heq, dist_comm, hdist] at this
    exact lt_irrefl _ this
  have hb' : ball p r ⊆ ball 0 R := by
    intro z hz
    refine mem_ball.mpr ?_
    unfold R
    linarith [mem_ball.mp (hb hz).1, lt_min_iff.mp ha' |>.1, dist_triangle z q 0,
      dist_zero_right q]
  have hsize : r*R ≤ ε :=
    (le_div_iff₀ hR).mp (by linarith [(lt_min_iff.mp ha').2])
  have hp := (show p ∈ (ν (-1)).support \ Q by rw [← D.range_eq]; exact mem_range_self y).1
  obtain ⟨_, _, _, _, hv⟩ := hu h hsel le_rfl ⟨hε, min_le_left ..⟩ p hp hr hsize hb'
    ((measure_mono hb).trans_lt ha)
  have hk := hv.chosen_curvature D h.2.2.2.1 h.2.2.2.2.1 hr y
    (mem_ball_self (div_pos hv.1.1 (by norm_num)))
  simp only [mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  exact hk.trans_lt hbound

end LeanGeometry.Ilmanen1995
