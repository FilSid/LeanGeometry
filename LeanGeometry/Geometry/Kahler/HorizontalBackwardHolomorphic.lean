module

public import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Holomorphic gradients from the real Hessian

In a holomorphic chart the connection correction commutes with rotation.
A complex-linear covariant Hessian therefore gives the Cauchy–Riemann
equations for the coordinate gradient. Finite-dimensional analyticity
upgrades these equations to the regularity used by the flow theorem.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem differentiableAt_of_rotate {F : V → V} {z : V}
    (hd : DifferentiableAt ℝ F z)
    (hi : ∀ v, fderiv ℝ F z (I • v) = I • fderiv ℝ F z v) : DifferentiableAt ℂ F z := by
  have hc (c : ℂ) (v : V) : c • v = c.re • v + c.im • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, Complex.re_add_im]
  let L : V →L[ℂ] V := {
    toFun := fderiv ℝ F z
    map_add' := map_add _
    map_smul' := fun c v ↦ by
      change fderiv ℝ F z (c • v) = c • fderiv ℝ F z v
      rw [hc c v, map_add, map_smul, map_smul, hi, ← hc]
    cont := (fderiv ℝ F z).continuous }
  exact (differentiableAt_iff_restrictScalars ℝ hd).mpr ⟨L, rfl⟩

/-- A covariant Hessian commuting with the complex structure makes the
gradient holomorphic throughout the chart. -/
theorem IsPositiveForm.contDiffAt_chartGradient_of_hessian_rotate (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X)
    (hh : ∀ y : E, S y ∈ e.val.target → ∀ v,
      let H := chartRealCovDeriv w e (hw.chartRealGradient p e) y
      H (I • v) = I • H v)
    {z : V} (hz : z ∈ e.val.target) : ContDiffAt ℂ ω (hw.chartGradient p e) z := by
  have hd : DifferentiableOn ℂ (hw.chartGradient p e) e.val.target := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    refine differentiableAt_of_rotate ((hw.chartGradient_smooth p e hx).differentiableAt
      (by simp)) fun v ↦ ?_
    have hmem : S (T x) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
    have he := hh (T x) hmem (T v)
    dsimp only at he
    rw [chartRealCovDeriv_apply, chartRealCovDeriv_apply, hw.chartRealConnection_rotate e hmem,
      smul_add, add_left_inj] at he
    unfold IsPositiveForm.chartRealGradient at he
    rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
      ContinuousLinearEquiv.symm_apply_apply] at he
    apply (T).injective
    change T (fderiv ℝ (hw.chartGradient p e) x (S (I • T v))) =
      I • T (fderiv ℝ (hw.chartGradient p e) x (S (T v))) at he
    rw [show S (I • T v) = I • S (T v) from rfl,
      ContinuousLinearEquiv.symm_apply_apply] at he
    exact he
  exact (hd.contDiffOn_of_finiteDimensional e.val.open_target).contDiffAt
    (e.val.open_target.mem_nhds hz)

end LeanGeometry.Kahler
