module

public import LeanGeometry.Ilmanen1995.PlaneGraph
public import LeanGeometry.Ilmanen1995.FrameGraphNormalCurvature
import all LeanGeometry.Ilmanen1995.FrameGraphNormalCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Comparing graph Hessians and normal curvature in any codimension

A vertical vector differs from its normal projection by a tangent vector.
The horizontal coordinate of this tangent vector is already controlled by
the normal projection. Only its vertical part costs the slope of the graph.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped InnerProductSpace

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Fin 2 → E} {F : P → E} {U : Set P} {x : P}

omit [FiniteDimensional ℝ E] in
public theorem inner_planeLift_eq_zero {w : E} (hw : planeCoords e w = 0) (u : P) :
    ⟪planeLift e u, w⟫_ℝ = 0 := by
  have h₁ : ⟪e 0, w⟫_ℝ = 0 := congrArg Prod.fst hw
  have h₂ : ⟪e 1, w⟫_ℝ = 0 := congrArg Prod.snd hw
  simp [planeLift_apply, inner_add_left, real_inner_smul_left, h₁, h₂]

namespace IsPlaneShrinkerGraphOn

public theorem vertical_le_normal (h : IsPlaneShrinkerGraphOn e F U)
    (ho : IsOpen U) (hx : x ∈ U) (hs : ‖D F x - planeLift e‖ ≤ quantitativeCGrad)
    {w : E} (hw : planeCoords e w = 0) :
    ‖w‖ ≤ 3 / 2 * ‖(Submodule.span ℝ (range fun i ↦ D F x (frame i)))ᗮ.starProjection w‖ := by
  rw [span_plane_image]
  let T := LinearMap.range (D F x).toLinearMap
  let N := Tᗮ.starProjection w
  have ht : w - N ∈ T := by
    rw [← Submodule.orthogonal_orthogonal T]
    exact Submodule.sub_starProjection_mem_orthogonal w
  obtain ⟨u, hu⟩ := ht
  change D F x u = w - N at hu
  have he : u = -planeCoords e N := by rw [← h.planeCoords_fderiv ho hx u, hu, map_sub, hw, zero_sub]
  have hu' : ‖u‖ ≤ ‖N‖ := by rw [he, norm_neg]; exact norm_planeCoords_le h.1 _
  calc
    ‖w‖ ≤ ‖w - planeLift e u‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [norm_sub_sq_real, real_inner_comm, inner_planeLift_eq_zero hw]
      linarith [sq_nonneg ‖planeLift e u‖]
    _ = ‖N + (D F x - planeLift e) u‖ := by
      rw [sub_apply, hu, ← add_sub_assoc, add_sub_cancel]
    _ ≤ ‖N‖ + ‖D F x - planeLift e‖ * ‖u‖ := (norm_add_le _ _).trans
      (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _))
    _ ≤ 3 / 2 * ‖N‖ := by
      unfold quantitativeCGrad at hs
      linarith [mul_le_mul hs hu' (norm_nonneg _) (by norm_num)]

public theorem metric_unit_le (h : IsPlaneShrinkerGraphOn e F U)
    (ho : IsOpen U) (hx : x ∈ U) (hs : ‖D F x - planeLift e‖ ≤ quantitativeCGrad)
    {v : P} (hv : ‖v‖ = 1) : ‖D F x v‖ ^ 2 ≤ 5 / 2 := by
  let w := (D F x - planeLift e) v
  have hw : planeCoords e w = 0 := by
    rw [show w = _ from sub_apply _ _ _, map_sub,
      h.planeCoords_fderiv ho hx, planeCoords_planeLift h.1, sub_self]
  have hsplit : D F x v = planeLift e v + w := (add_sub_cancel _ _).symm
  have hh : ‖w‖ ≤ 1/2 := ((D F x - planeLift e).le_opNorm v).trans
    (by rw [hv, mul_one]; exact hs)
  rw [hsplit, norm_add_sq_real, inner_planeLift_eq_zero hw]
  have hl := norm_planeLift_le_three_halves h.1 v
  rw [hv] at hl
  linarith [pow_le_pow_left₀ (norm_nonneg _) hh 2, pow_le_pow_left₀ (norm_nonneg _) hl 2]

/-- The rough Hessian estimate used to continue a graph up to a prescribed radius.
The argument polarizes the ambient-vector-valued second derivative. -/
public theorem hessian_le (h : IsPlaneShrinkerGraphOn e F U)
    (ho : IsOpen U) (hx : x ∈ U) (hs : ‖D F x - planeLift e‖ ≤ quantitativeCGrad) :
    ‖D (D F) x‖ ≤ 4 * chartMaxNormalCurvature F x := by
  let k := chartMaxNormalCurvature F x
  let H := D (D F) x
  have hi := h.injective_fderiv ho hx
  have hk : 0 ≤ k := chartMaxNormalCurvature_nonneg hi
  have hd (v : P) : ‖H v v‖ ≤ 3 / 2 * k * ‖D F x v‖ ^ 2 := by
    rw [mul_assoc]
    exact (h.vertical_le_normal ho hx hs (h.planeCoords_hessian ho hx v v)).trans
      (mul_le_mul_of_nonneg_left (norm_chartNormalHessian_self_le hi _) (by norm_num))
  have h4 : 0 ≤ 4 * k := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h4
  intro a ha
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h4
  intro b hb
  have hsym : H b a = H a b :=
    ((h.2.1.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq b a
  have hid : (4 : ℝ) • H a b = H (a + b) (a + b) - H (a - b) (a - b) := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsym]
    module
  have hsum : ‖D F x (a + b)‖ ^ 2 + ‖D F x (a - b)‖ ^ 2 ≤ 10 := by
    rw [map_add, map_sub, parallelogram_law_with_norm ℝ]
    linarith [h.metric_unit_le ho hx hs ha, h.metric_unit_le ho hx hs hb]
  have hle : 4 * ‖H a b‖ ≤ 3 / 2 * k * 10 := by
    calc
      _ = ‖H (a + b) (a + b) - H (a - b) (a - b)‖ := by
        rw [← hid, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (hd _) (hd _)).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum (by positivity)))
  change ‖H a b‖ ≤ 4 * k
  linarith

end IsPlaneShrinkerGraphOn

end LeanGeometry.Ilmanen1995
