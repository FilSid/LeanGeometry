module

public import LeanGeometry.Ilmanen1995.LocalUnitSheetGraphs
public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import all LeanGeometry.Ilmanen1995.GraphNormalDefect
import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusSheetCount
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Small-slope patches in a single almost-unit sheet must overlap -/

namespace LeanGeometry.Ilmanen1995

open LeanGeometry.Huisken1990 MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : E} {s η L : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
public theorem square_image_small
    (e : OrthonormalBasis (Fin 3) ℝ E) {z : P} {g : P → ℝ} (hL : 0 < L)
    (hg : ContDiffOn ℝ 1 g (ball z (3 * L)))
    (hs : ∀ y ∈ ball z (3 * L), ‖D g y‖ ≤ quantitativeCGrad)
    (hd : dist (frameGraphParam e g z) q < L/100) :
    frameGraphParam e g '' closedBall z (13 * L / 20) ⊆ ball q L := by
  rintro _ ⟨y, hy, rfl⟩
  have hb := (closedBall_subset_ball (by linarith : 13 * L / 20 < 3 * L)) hy
  have hm := (convex_ball z (3*L)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (hg.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt_one)
    hs (mem_ball_self (by positivity)) hb
  rw [Real.norm_eq_abs] at hm
  have hp := norm_sub_sq_le_two_frameCoord_sq_add_height_sq e
    (frameGraphParam e g y) (frameGraphParam e g z)
  have he (x : P) : ⟪frameGraphParam e g x, e 2⟫_ℝ = g x := by
    simp [frameGraphParam, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp e.orthonormal]
  rw [coord_graph, coord_graph, inner_sub_left, he, he] at hp
  have hs' := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs, quantitativeCGrad] at hs'
  have h₁ : ‖y - z‖ ≤ 13 * L / 20 := by simpa [mem_closedBall, dist_eq_norm] using hy
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₃ : dist (frameGraphParam e g y) (frameGraphParam e g z) ≤ 39 * L / 40 := by
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 39 * L / 40)]
    linarith
  exact mem_ball.mpr (by linarith [dist_triangle (frameGraphParam e g y) (frameGraphParam e g z) q])

private theorem square_image_area_le
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (e : OrthonormalBasis (Fin 3) ℝ E) {z : P} {g : P → ℝ}
    (hL : 0 < L) (hclass : ContDiffOn ℝ 1 g (ball z (3*L)))
    (hi : frameGraphParam e g '' ball z (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hs : frameGraphParam e g '' closedBall z (13 * L / 20) ⊆ ball p s) :
    4 * (13 * L / 20)^2 ≤
      (surfaceVarifoldMass (V j)).real (frameGraphParam e g '' closedBall z (13 * L / 20)) := by
  let B := closedBall z (13 * L / 20)
  let T := frameGraphParam e g '' B
  have hb : B ⊆ ball z (3*L) := closedBall_subset_ball (by linarith)
  have hm : MeasurableSet T := ((isCompact_closedBall _ _).image_of_continuousOn
    ((contDiffOn_frameGraphParam e hclass).continuousOn.mono hb)).measurableSet
  have hsub : T ⊆ (surfaceVarifoldMass (V j)).support ∩ ball p s :=
    subset_inter ((image_mono hb).trans hi) hs
  have he : (surfaceVarifoldMass (V j)) T = (μHE[2] : Measure E) T := by
    have h := congrArg (fun μ : Measure E ↦ μ T) (hc.area hg j)
    simpa only [Measure.restrict_apply hm, inter_eq_self_of_subset_left (show T ⊆ ball p s from hs),
      inter_eq_self_of_subset_left hsub] using h
  have ha := integral_frameCoord_frameGraphParam_area e isOpen_ball hclass hb
    measurableSet_closedBall (continuousOn_const (c := (1:ℝ)))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at ha
  change _ ≤ (surfaceVarifoldMass (V j)).real T
  rw [measureReal_def, he, ← measureReal_def, ha]
  have hvol : (∫ _ in B, (1:ℝ)) = 4 * (13 * L / 20)^2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_closedBall_plane _ (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  rw [← hvol]
  have hJ := (graph_continuities e isOpen_ball hclass z).2.1
  refine setIntegral_mono_on (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    ((hJ.mono hb).integrableOn_compact (isCompact_closedBall _ _)) measurableSet_closedBall ?_
  intro x hx
  rw [surfaceDensity_frameGraphParam_eq e
    ((hclass.contDiffAt (isOpen_ball.mem_nhds (hb hx))).differentiableAt_one)]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (D g x (1,0)), sq_nonneg (D g x (0,1))])

/-- A pair of graph patches centered sufficiently close together has common
points. Otherwise two horizontal squares exceed the ambient ball mass. -/
public theorem HasLocalUnitSheets.graph_patches_inter
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hη : η ≤ 1/20) (hL : L ∈ Ioc 0 s) (hsub : ball q L ⊆ ball p s)
    (e f : OrthonormalBasis (Fin 3) ℝ E) {z w : P} {g u : P → ℝ}
    (h₁ : ContDiffOn ℝ 1 g (ball z (3*L)))
    (h₂ : ContDiffOn ℝ 1 u (ball w (3*L)))
    (hi₁ : frameGraphParam e g '' ball z (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hi₂ : frameGraphParam f u '' ball w (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hs₁ : ∀ y ∈ ball z (3 * L), ‖D g y‖ ≤ quantitativeCGrad)
    (hs₂ : ∀ y ∈ ball w (3 * L), ‖D u y‖ ≤ quantitativeCGrad)
    (hd₁ : dist (frameGraphParam e g z) q < L/100)
    (hd₂ : dist (frameGraphParam f u w) q < L/100) :
    ((frameGraphParam e g '' closedBall z (13 * L / 20)) ∩
      (frameGraphParam f u '' closedBall w (13 * L / 20))).Nonempty := by
  let := hc.2.1.1 j
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass (V j)
  let X := frameGraphParam e g '' closedBall z (13 * L / 20)
  let Y := frameGraphParam f u '' closedBall w (13 * L / 20)
  have hL' := hL.1
  have hx : X ⊆ ball q L := square_image_small e hL' h₁ hs₁ hd₁
  have hy : Y ⊆ ball q L := square_image_small f hL' h₂ hs₂ hd₂
  have hx' := square_image_area_le hc hg j e hL' h₁ hi₁ (hx.trans hsub)
  have hy' := square_image_area_le hc hg j f hL' h₂ hi₂ (hy.trans hsub)
  have hm : MeasurableSet Y := ((isCompact_closedBall _ _).image_of_continuousOn
    ((contDiffOn_frameGraphParam f h₂).continuousOn.mono
      (closedBall_subset_ball (by linarith)))).measurableSet
  by_contra h
  have hd : Disjoint X Y := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have ht := (measureReal_mono (μ := surfaceVarifoldMass (V j)) (union_subset hx hy)
    measure_ball_lt_top.ne).trans ((hc.2.2.1 j).1 q (hsub (mem_ball_self hL')) L hL)
  rw [measureReal_union hd hm (measure_mono hx |>.trans_lt measure_ball_lt_top).ne
    (measure_mono hy |>.trans_lt measure_ball_lt_top).ne] at ht
  have hπ : Real.pi * (1 + η) < 338 / 100 := by
    have hl := mul_le_mul_of_nonneg_left (show 1 + η ≤ 1 + 1/20 by linarith) Real.pi_pos.le
    linarith [Real.pi_lt_d2]
  unfold X Y at ht
  linarith [mul_lt_mul_of_pos_right hπ (sq_pos_of_pos hL')]

end LeanGeometry.Ilmanen1995
