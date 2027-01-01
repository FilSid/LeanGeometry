module

public import LeanGeometry.Ilmanen1995.AtlasComponentCurvature
public import LeanGeometry.Ilmanen1995.SheetPrescribedCurvature
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From prescribed local sheets to the atlas curvature bound

The comparison retains the actual radius of the given closed ball. Smaller
sheet windows may be used if they occupy a fixed positive fraction of it.
-/

namespace LeanGeometry.Ilmanen1995
open MeasureTheory Metric Set
local notation "P" => ℝ × ℝ
local notation "basis" => Module.Basis.finTwoProd ℝ

private theorem norm_add_radius_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {x : E} {s R : ℝ} (hs : 0 < s) (hb : closedBall x s ⊆ ball 0 R) :
    ‖x‖ + s < R := by
  by_cases hx : x = 0
  · obtain ⟨u, hu⟩ := exists_norm_eq E hs.le
    subst x
    have hh := mem_ball.mp (hb (mem_closedBall.mpr (by simp [hu] : dist u 0 ≤ s)))
    simpa [hu] using hh
  have hp := norm_pos_iff.mpr hx
  let t := s / ‖x‖
  have ht : 0 < t := div_pos hs hp
  have he : t * ‖x‖ = s := div_mul_cancel₀ _ hp.ne'
  have hu : x + t • x ∈ closedBall x s := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, he]
  have hh := mem_ball.mp (hb hu)
  rw [dist_zero_right, show x + t • x = (1 + t) • x by rw [add_smul, one_smul], norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), add_mul, one_mul, he] at hh
  exact hh

namespace UnconditionalShrinkerAtlasData

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace P M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q A : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)} {τ : A → SurfacePlane E}
    {r s η ε δ σ R : ℝ} {μ : ℝ → Measure E} {y₀ : E} {T d : ℝ}
    {P₀ : ℝ → E → SurfacePlane E}

/-- The intrinsic estimate on local sheets at their given radius controls the
chosen atlas chart even at a crossing and without a common center for all sheets. -/
public theorem chosen_curvature_le_of_sheets (y : D.atlas.manifold)
    (h : HasIntegralGaussianBlowup μ y₀ T ν W A θ τ P₀ d)
    (hc : HasLocalUnitSheets W θ (D.atlas.immersion y) r η V)
    (hη : 0 < η) (hdim : Module.finrank ℝ E = 3)
    (hsmall : r * (‖D.atlas.immersion y‖ + r) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2) :
    let i := D.atlas.chosenIdx y
    Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis
      (D.atlas.sheetChart i y)) * r ≤ 4096 * δ := by
  obtain ⟨_, _, _, hW, hg, _⟩ := h
  rw [show 4096 * δ = 2 * (2048 * δ) by ring]
  refine D.chosen_curvature_le_of_cover y (V := V) (U := ball (D.atlas.immersion y) r)
    hc.1 hW (fun q hq ↦ (hc.2.2.2 q hq.2).1.mp hq.1)
    (fun j hj ↦ hc.smooth_graph hg j ⟨hj, mem_ball_self hc.1⟩) ?_
  intro j hj
  exact hc.intrinsic_curvature_le hg hη j hdim hsmall hε hδ hδ' herr _
    ⟨hj, mem_ball_self (div_pos hc.1 (by norm_num))⟩

/-- Retain the prescribed scale even when the sheet construction loses a
factor in radius. The ball inclusion gives the precise shrinker drift bound. -/
public theorem chosen_curvature_le_of_comparable_sheets (y : D.atlas.manifold)
    (h : HasIntegralGaussianBlowup μ y₀ T ν W A θ τ P₀ d)
    (hc : HasLocalUnitSheets W θ (D.atlas.immersion y) r η V)
    (hη : 0 < η) (hdim : Module.finrank ℝ E = 3)
    (hs : 0 < s) (hsmall : s * R ≤ ε)
    (hb : closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q)
    (hσ : 0 < σ) (hlo : σ * s ≤ r) (hhi : r ≤ s)
    (hε : ε ≤ 1/1024) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2) :
    let i := D.atlas.chosenIdx y
    Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis
      (D.atlas.sheetChart i y)) * s ≤ 4096 * δ / σ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num : 0 < Module.finrank ℝ E)
  have hx := norm_add_radius_lt hs (hb.trans sdiff_subset)
  have hr := hc.1
  have hsm : r * (‖D.atlas.immersion y‖ + r) ≤ ε :=
    (mul_le_mul hhi ((add_le_add_right hhi _).trans hx.le) (by positivity) hs.le).trans hsmall
  have ht := D.chosen_curvature_le_of_sheets y h hc hη hdim hsm hε hδ hδ' herr
  dsimp only at ht ⊢
  rw [le_div_iff₀ hσ, mul_assoc, mul_comm s]
  exact (mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg _)).trans ht

end UnconditionalShrinkerAtlasData
end LeanGeometry.Ilmanen1995
