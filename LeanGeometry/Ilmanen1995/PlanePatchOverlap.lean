module

public import LeanGeometry.Ilmanen1995.LocalUnitSheetGraphs
public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
public import LeanGeometry.Ilmanen1995.PlaneGraphDensity
import LeanGeometry.Ilmanen1995.PlaneGraphArea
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

omit [MeasurableSpace E] [BorelSpace E] in
public theorem IsPlaneShrinkerGraphOn.square_subset
    {e : Fin 2 → E} {z : P} {F : P → E}
    (h : IsPlaneShrinkerGraphOn e F (ball z (3*L))) (hL : 0 < L)
    (hs : ∀ y ∈ ball z (3 * L), ‖D F y - planeLift e‖ ≤ quantitativeCGrad)
    (hd : dist (F z) q < L/100) :
    F '' closedBall z (13 * L / 20) ⊆ ball q L := by
  rintro _ ⟨y, hy, rfl⟩
  have hb := (closedBall_subset_ball (by linarith : 13 * L / 20 < 3 * L)) hy
  have hm := (convex_ball z (3*L)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (h.2.1.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num))
    (fun x hx ↦ h.differential_le isOpen_ball hx (hs x hx)) (mem_ball_self (by positivity)) hb
  rw [← dist_eq_norm, ← dist_eq_norm] at hm
  exact mem_ball.mpr (by linarith [mem_closedBall.mp hy, dist_triangle (F y) (F z) q])

private theorem square_image_area_le
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) {e : Fin 2 → E} {z : P} {F : P → E}
    (hL : 0 < L) (hclass : IsPlaneShrinkerGraphOn e F (ball z (3*L)))
    (hi : F '' ball z (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hs : F '' closedBall z (13 * L / 20) ⊆ ball p s) :
    4 * (13 * L / 20)^2 ≤ (surfaceVarifoldMass (V j)).real (F '' closedBall z (13 * L / 20)) := by
  let B := closedBall z (13 * L / 20)
  let T := F '' B
  have hb : B ⊆ ball z (3*L) := closedBall_subset_ball (by linarith)
  have hm : MeasurableSet T := ((isCompact_closedBall _ _).image_of_continuousOn
    (hclass.2.1.continuousOn.mono hb)).measurableSet
  have hsub : T ⊆ (surfaceVarifoldMass (V j)).support ∩ ball p s :=
    subset_inter ((image_mono hb).trans hi) hs
  have he : (surfaceVarifoldMass (V j)) T = (μHE[2] : Measure E) T := by
    have h := congrArg (fun μ : Measure E ↦ μ T) (hc.area hg j)
    simpa only [Measure.restrict_apply hm, inter_eq_self_of_subset_left (show T ⊆ ball p s from hs),
      inter_eq_self_of_subset_left hsub] using h
  let := hc.2.1.1 j
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass (V j)
  have hf := (measure_mono (μ := surfaceVarifoldMass (V j)) hs).trans_lt measure_ball_lt_top
  apply (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
  have hi' := (hclass.projectedChart isOpen_ball).regular
  rw [he, ← volume_closedBall_plane z (by positivity),
    euclideanHausdorffMeasure_image_eq_gramArea isOpen_ball (hclass.2.1.of_le (by norm_num))
      (fun y hy ↦ (hi'.2.2 y hy).2.2.2) hi'.2.1 hb measurableSet_closedBall,
    withDensity_apply _ measurableSet_closedBall]
  calc
    _ = ∫⁻ _ in B, (1 : ℝ≥0∞) := by simp [B]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      rw [coareaAreaDensity, indicator_of_mem (hb hy)]
      exact ENNReal.one_le_ofReal.mpr (hclass.one_le_surfaceDensity isOpen_ball (hb hy))

/-- A pair of graph patches centered sufficiently close together has common
points. Otherwise two horizontal squares exceed the ambient ball mass. -/
public theorem HasLocalUnitSheets.plane_patches_inter
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hη : η ≤ 1/20) (hL : L ∈ Ioc 0 s) (hsub : ball q L ⊆ ball p s)
    {e f : Fin 2 → E} {z w : P} {g u : P → E}
    (h₁ : IsPlaneShrinkerGraphOn e g (ball z (3*L)))
    (h₂ : IsPlaneShrinkerGraphOn f u (ball w (3*L)))
    (hi₁ : g '' ball z (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hi₂ : u '' ball w (3*L) ⊆ (surfaceVarifoldMass (V j)).support)
    (hs₁ : ∀ y ∈ ball z (3 * L), ‖D g y - planeLift e‖ ≤ quantitativeCGrad)
    (hs₂ : ∀ y ∈ ball w (3 * L), ‖D u y - planeLift f‖ ≤ quantitativeCGrad)
    (hd₁ : dist (g z) q < L/100)
    (hd₂ : dist (u w) q < L/100) :
    ((g '' closedBall z (13 * L / 20)) ∩
      (u '' closedBall w (13 * L / 20))).Nonempty := by
  let := hc.2.1.1 j
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass (V j)
  let X := g '' closedBall z (13 * L / 20)
  let Y := u '' closedBall w (13 * L / 20)
  have hL' := hL.1
  have hx : X ⊆ ball q L := h₁.square_subset hL' hs₁ hd₁
  have hy : Y ⊆ ball q L := h₂.square_subset hL' hs₂ hd₂
  have hx' := square_image_area_le hc hg j hL' h₁ hi₁ (hx.trans hsub)
  have hy' := square_image_area_le hc hg j hL' h₂ hi₂ (hy.trans hsub)
  have hm : MeasurableSet Y := ((isCompact_closedBall _ _).image_of_continuousOn
    (h₂.2.1.continuousOn.mono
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
