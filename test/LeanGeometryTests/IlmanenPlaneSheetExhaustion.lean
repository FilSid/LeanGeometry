module

import LeanGeometry.Ilmanen1995.PlaneSheetExhaustion
import LeanGeometry.Ilmanen1995.PlaneSheetSmooth
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LeanGeometryTests.IlmanenPlaneSheetExhaustion

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set
open scoped ContDiff

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

assert_no_sorry planeTransversePoints
assert_no_sorry IsPlaneShrinkerGraphOn.mem_transverse
assert_no_sorry IsPlaneShrinkerGraphOn.differential_le
assert_no_sorry IsPlaneShrinkerGraphOn.one_le_surfaceDensity
assert_no_sorry HasUnitSmoothShrinkerGraphAt.transverse_plane_graph
assert_no_sorry HasUnitSmoothShrinkerGraphAt.exists_principal_plane_graph
assert_no_sorry exists_uniform_plane_graph_extension
assert_no_sorry HasUnitSmoothShrinkerGraphAt.exists_extended_principal_plane_graph
assert_no_sorry IsPlaneShrinkerGraphOn.square_subset
assert_no_sorry HasLocalUnitSheets.plane_patches_inter
assert_no_sorry HasLocalUnitSheets.support_subset_plane_graph
assert_no_sorry HasLocalUnitSheets.prescribed_plane_graph_of_curvature
assert_no_sorry IsPlaneShrinkerGraphOn.smooth_on_sheet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : E} {s η δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- Applying the extension and regularity results to a real sheet gives
one smooth disk of parameters whose restriction covers the entire
prescribed inner support. No dimension bound on the ambient space is used. -/
private theorem whole_sheet_smooth
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hη : η ≤ 1/20) (hδ : δ ≤ 1/512)
    (hcurv : ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2048*δ)
    (hq : q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/8)) :
    ∃ (e : Fin 2 → E) (F : P → E),
      let z := planeCoords e q
      let Ω := ball z (3*(s/1024))
      let U := ball q (s/102400)
      F z = q ∧ D F z = planeLift e ∧ IsPlaneShrinkerGraphOn e F Ω ∧
      ContDiffOn ℝ ∞ F Ω ∧
      F '' (Ω ∩ F ⁻¹' U) = (surfaceVarifoldMass (V j)).support ∩ U := by
  obtain ⟨e, F, hp, hd, hF, hi, hs, _, hcov⟩ :=
    hc.prescribed_plane_graph_of_curvature hg j hη hδ hcurv hq
  refine ⟨e, F, hp, hd, hF, ?_, ?_⟩
  · apply hF.smooth_on_sheet isOpen_ball hi hs (B := ball p s)
    intro y hy
    refine hc.smooth_graph hg j ⟨hi (mem_image_of_mem _ hy), mem_ball.mpr ?_⟩
    have hs' := hc.1
    have hdist := (convex_ball (planeCoords e q) (3*(s/1024))).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hF.2.1.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num))
      (fun x hx ↦ hF.differential_le isOpen_ball hx (hs x hx))
      (mem_ball_self (by positivity)) hy
    rw [hp, ← dist_eq_norm, ← dist_eq_norm] at hdist
    linarith [dist_triangle (F y) q p, mem_ball.mp hq.2, mem_ball.mp hy]
  · rw [image_inter_preimage]
    exact Subset.antisymm (inter_subset_inter_left _ hi) (subset_inter hcov inter_subset_right)

assert_no_sorry whole_sheet_smooth

end LeanGeometryTests.IlmanenPlaneSheetExhaustion
