module

public import LeanGeometry.Ilmanen1995.PlaneGraphMetric
public import LeanGeometry.Ilmanen1995.PrescribedMode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The trace equation tested on a single ambient direction

A fixed component of a vector-valued graph need not solve the scalar
shrinker equation. It satisfies the full inverse-Gram trace identity,
which suffices for the prescribed polar estimate.
-/

namespace LeanGeometry.Ilmanen1995
open Set Filter Function Topology
open scoped InnerProductSpace Matrix
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1,0) : P)
local notation "e₂" => ((0,1) : P)
local notation "frame" => (![e₁, e₂] : Fin 2 → P)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : P → E} {x : P}

/-- Hessian of a fixed linear component. -/
public theorem hessian_comp_plane_graph (A : E →L[ℝ] ℝ) (hF : ContDiffAt ℝ 2 F x)
    (u v : P) : D (D (A ∘ F)) x u v = A (D (D F) x u v) := by
  have he : (fun y ↦ D (A ∘ F) y v) =ᶠ[𝓝 x] fun y ↦ A (D F y v) := by
    filter_upwards [hF.eventually (by simp)] with y hy
    rw [(A.hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    rfl
  have hd := (((A.contDiff.contDiffAt.comp x hF).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hg := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h₁ := hd.clm_apply (hasFDerivAt_const v x)
  have h₂ := A.hasFDerivAt.comp x (hg.clm_apply (hasFDerivAt_const v x))
  have h := (h₁.congr_of_eventuallyEq he.symm).unique h₂
  simpa using DFunLike.congr_fun h u

variable [FiniteDimensional ℝ E] {e : Fin 2 → E} {Ω : Set P}

namespace IsPlaneShrinkerGraphOn

/-- The inverse Gram trace of the ambient Hessian is the full vertical
drift. Testing only against the moving normal space gives this identity
because the graph has identity horizontal coordinates. -/
public theorem inverse_trace_eq (h : IsPlaneShrinkerGraphOn e F Ω) (ho : IsOpen Ω)
    (hx : x ∈ Ω) :
    (∑ i, ∑ j, (Matrix.gram ℝ (fun l ↦ D F x (frame l)))⁻¹ i j • D (D F) x (frame i) (frame j)) +
      (2:ℝ)⁻¹ • F x = (2:ℝ)⁻¹ • D F x x := by
  let V (i : Fin 2) := D F x (frame i)
  let T := Submodule.span ℝ (range V)
  let H := ∑ i, ∑ j, (Matrix.gram ℝ V)⁻¹ i j • D (D F) x (frame i) (frame j)
  have hproj : Tᗮ.starProjection (H + (2:ℝ)⁻¹ • F x) = 0 := by
    rw [map_add, map_smul]
    have hr := h.2.2.2 x hx
    rw [chartShrinkerResidual, chartNormalPosition, mul_one, sub_zero] at hr
    exact hr
  have ht : H + (2:ℝ)⁻¹ • F x ∈ T := by
    simpa only [Submodule.orthogonal_orthogonal] using
      (Tᗮ.starProjection_apply_eq_zero_iff.mp hproj)
  have hsub : T ≤ LinearMap.range (D F x).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨frame i,rfl⟩
  obtain ⟨u, hu⟩ := hsub ht
  change D F x u = H + (2:ℝ)⁻¹ • F x at hu
  have hH : planeCoords e H = 0 := by
    simp only [H, map_sum, map_smul, h.planeCoords_hessian ho hx, smul_zero, Finset.sum_const_zero]
  have hq := congrArg (planeCoords e) hu
  rw [h.planeCoords_fderiv ho hx, map_add, map_smul, hH, h.2.2.1 _ hx, zero_add] at hq
  rw [hq, map_smul] at hu
  exact hu.symm

/-- Scalar Laplacian estimate for any fixed unit ambient vector. -/
public theorem directional_trace_error (h : IsPlaneShrinkerGraphOn e F Ω) (ho : IsOpen Ω)
    (hx : x ∈ Ω) {n : E} (hn : ‖n‖ = 1) :
    |PrescribedMode.traceH ((innerSL ℝ n) ∘ F) x + ⟪n,F x - D F x x⟫_ℝ / 2| ≤
      2 * ‖D F x - planeLift e‖^2 * ‖D (D F) x‖ := by
  let H (i j : Fin 2) := ⟪n,D (D F) x (frame i) (frame j)⟫_ℝ
  have he (i : Fin 2) : ‖frame i‖ = 1 := by fin_cases i <;> simp [Prod.norm_def]
  have hb (i j) : |H i j| ≤ ‖D (D F) x‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn, one_mul]
    exact ((D (D F) x (frame i)).le_opNorm (frame j)).trans
      (by rw [he, mul_one]; simpa only [he, mul_one] using (D (D F) x).le_opNorm (frame i))
  have htrace := h.trace_error ho hx H hb
  have hdir := congrArg (fun w ↦ ⟪n,w⟫_ℝ) (h.inverse_trace_eq ho hx)
  simp only [inner_add_right, real_inner_smul_right, inner_sum] at hdir
  have hT : PrescribedMode.traceH ((innerSL ℝ n) ∘ F) x = H 0 0 + H 1 1 := by
    rw [PrescribedMode.traceH, hessian_comp_plane_graph _ (h.2.1.contDiffAt (ho.mem_nhds hx)),
      hessian_comp_plane_graph _ (h.2.1.contDiffAt (ho.mem_nhds hx))]
    rfl
  rw [hT, inner_sub_right]
  refine le_trans (le_of_eq (congrArg abs ?_)) htrace
  unfold H
  linarith only [hdir]

end IsPlaneShrinkerGraphOn
end LeanGeometry.Ilmanen1995
