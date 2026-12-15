module

public import LeanGeometry.Ilmanen1995.StrongChartEquation
import all LeanGeometry.Ilmanen1995.ChartHolderAlgebra
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
import all LeanGeometry.Ilmanen1995.VectorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartEquation
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.CenteredChartEquation
import all LeanGeometry.Ilmanen1995.CenteredChartEstimates
import all LeanGeometry.Ilmanen1995.CenteredShrinkerVariation
import all LeanGeometry.Ilmanen1995.ShrinkerGraphSecondDerivatives
import all LeanGeometry.Ilmanen1995.StrongChartEquation
import all LeanGeometry.Ilmanen1995.MaterialNormalField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Taking the normal projection to obtain Ilmanen (5) -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Set Plane} {a : ℝ} {u : Plane → ℝ} {G : Plane → E} {n : ℕ}
local notation "Coeffs" => Fin 2 → Fin 2 → ℝ
local notation "Dual" => Plane →L[ℝ] ℝ

variable {F : Plane → Plane →L[ℝ] E} {q : Plane → ℝ} {b : Plane → Plane → ℝ}
    {x p : Plane} {L : Plane →L[ℝ] E}
variable {S U : Set E} {π₀ : E →L[ℝ] Plane}
open Huisken1990

omit [FiniteDimensional ℝ E] in
private theorem differential_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : Plane → X} (hh : DifferentiableAt ℝ (fderiv ℝ g) x) (v w : Plane) :
    fderiv ℝ (partialAlong w g) x v = fderiv ℝ (fderiv ℝ g) x v w := by
  unfold partialAlong
  rw [fderiv_clm_apply (u := fun _ ↦ w) hh (differentiableAt_const _)]
  simp

omit [FiniteDimensional ℝ E] in
private theorem coord_hessian (ho : IsOpen V) (hx : x ∈ V)
    (hc : ContDiffOn ℝ 2 G V) (v : E) (a b : Plane) :
    fderiv ℝ (fderiv ℝ (coordFunction v G)) x a b =
      ⟪v,fderiv ℝ (fderiv ℝ G) x a b⟫_ℝ := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ G) V := hc.fderiv_of_isOpen ho (by norm_num)
  have hu : ContDiffOn ℝ 2 (coordFunction v G) V := contDiffOn_const.inner ℝ hc
  have hU : ContDiffOn ℝ 1 (fderiv ℝ (coordFunction v G)) V :=
    hu.fderiv_of_isOpen ho (by norm_num)
  have hn := ho.mem_nhds hx
  have hp : partialAlong b (coordFunction v G) =ᶠ[𝓝 x] coordFunction v (partialAlong b G) := by
    filter_upwards [hn] with y hy
    exact coord_derivative ((hc.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)) v b
  rw [← differential_apply ((hU.contDiffAt hn).differentiableAt_one),hp.fderiv_eq,
    coord_derivative (G := partialAlong b G) ((hD.contDiffAt hn).differentiableAt_one.clm_apply (differentiableAt_const _)),
    differential_apply ((hD.contDiffAt hn).differentiableAt_one)]

private theorem graph_residual (h : IsProjectedSurfaceChart S U π₀ V G)
    (hw : IsWeakShrinkerChartOn V G) (hg : HolderOrder V (1/2) G 2)
    (hx : x ∈ V) : chartShrinkerResidual 1 G frame 0 x = 0 := by
  let T := Submodule.span ℝ (range fun i ↦ fderiv ℝ G x (frame i))
  have hm : fderiv ℝ G x x ∈ T := by
    rw [show T = LinearMap.range (fderiv ℝ G x).toLinearMap from tangentSpan_eq_range G x]
    exact ⟨x,rfl⟩
  let Z := ∑ i, ∑ j, inverseMetric (fderiv ℝ G x) i j •
    (fderiv ℝ (fderiv ℝ G) x (frame i) (frame j))
  have hz : Z = -(2:ℝ)⁻¹ • (G x - fderiv ℝ G x x) := by
    apply ext_inner_left ℝ
    intro v
    have he := graph_equation h hw hg v hx
    have hG : ContDiffOn ℝ 2 G V := by
      simpa using hg.classical h.2.1 (by norm_num) (by norm_num)
    simp only [secondForm,coord_hessian h.2.1 hx hG,graphForce] at he
    simp only [Z,inner_sum,real_inner_smul_right]
    rw [show -(2:ℝ)⁻¹ * ⟪v,G x - fderiv ℝ G x x⟫_ℝ =
      -⟪v,G x - fderiv ℝ G x x⟫_ℝ / 2 by ring]
    exact he
  change Tᗮ.starProjection Z + (2 * (1:ℝ))⁻¹ • Tᗮ.starProjection (G x - 0) = 0
  rw [hz,map_smul,map_sub,T.starProjection_orthogonal_apply_eq_zero hm,sub_zero,
    sub_zero,mul_one,neg_smul,neg_add_cancel]

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
