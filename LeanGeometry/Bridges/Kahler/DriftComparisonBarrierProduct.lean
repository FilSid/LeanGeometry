module

public import LeanGeometry.Geometry.Kahler.ConeDrift
import LeanGeometry.Geometry.Kahler.GradientDivergence
import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import Mathlib.Tactic.Ring

/-! # The product rule for the weighted Kähler Laplacian -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Matrix Complex
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem chartGradient_mul (hw : IsPositiveForm w) (p q : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.chartGradient (p * q) e z =
      p (e.val.symm z) • hw.chartGradient q e z + q (e.val.symm z) • hw.chartGradient p e z := by
  have hp := (smooth_in_chart p e hz).differentiableAt (by simp)
  have hq := (smooth_in_chart q e hz).differentiableAt (by simp)
  have hdc : (globalDC n X (p * q)).val e z =
      p (e.val.symm z) • (globalDC n X q).val e z + q (e.val.symm z) • (globalDC n X p).val e z := by
    apply ContinuousAlternatingMap.ext
    intro a
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      globalDC_apply _ e hz]
    rw [show (p * q) ∘ e.val.symm = (p ∘ e.val.symm) * (q ∘ e.val.symm) from rfl,
      fderiv_mul hp hq]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  unfold chartGradient
  rw [hdc, map_add, map_smul, map_smul, smul_add, smul_comm (2 : ℝ) (p (e.val.symm z)),
    smul_comm (2 : ℝ) (q (e.val.symm z))]

private theorem chartGradient_divergence (hw : IsPositiveForm w) (p : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    LinearMap.trace ℝ V (fderiv ℝ (hw.chartGradient p e) z).toLinearMap +
      fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (hw.chartGradient p e z) =
        2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re := by
  have he : (fun y ↦ (1 : FunR) (e.val.symm y) • hw.chartGradient p e y) =
      hw.chartGradient p e := by funext y; exact one_smul ℝ _
  have hp : hw.gradientPair 1 p (e.val.symm z) = 0 := by
    rw [hw.gradientPair_apply 1 p e hz,
      show (1 : FunR) ∘ e.val.symm = Function.const V (1 : ℝ) from rfl, fderiv_const]
    rfl
  have h := hw.scaledGradient_divergence 1 p e hz
  dsimp only at h
  rw [he, hp, show (1 : FunR) (e.val.symm z) = (1 : ℝ) from rfl, one_mul, add_zero, one_smul] at h
  exact h

/-- The real weighted Laplacian product rule, in the same metric and
normalization as the weighted Stokes identity. -/
theorem driftLaplacian_mul (hw : IsPositiveForm w) (f p q : FunR) (x : X) :
    hw.driftLaplacian f (p * q) x = p x * hw.driftLaplacian f q x +
      q x * hw.driftLaplacian f p x + 2 * hw.gradientPair p q x := by
  let e := achart V x
  let z := e.val x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hx
  let U := fun y ↦ p (e.val.symm y) • hw.chartGradient q e y
  let W := fun y ↦ q (e.val.symm y) • hw.chartGradient p e y
  have hU := ((smooth_in_chart p e hz).smul (hw.chartGradient_smooth q e hz)).differentiableAt
    (by simp)
  have hW := ((smooth_in_chart q e hz).smul (hw.chartGradient_smooth p e hz)).differentiableAt
    (by simp)
  change DifferentiableAt ℝ U z at hU
  change DifferentiableAt ℝ W z at hW
  have hmul : hw.chartGradient (p * q) e =ᶠ[𝓝 z] U + W := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    exact hw.chartGradient_mul p q e hy
  have htrace := hw.chartGradient_divergence (p * q) e hz
  rw [hmul.fderiv_eq, hmul.self_of_nhds, fderiv_add hU hW, ContinuousLinearMap.toLinearMap_add,
    map_add, Pi.add_apply, map_add] at htrace
  have hUtrace := hw.scaledGradient_divergence p q e hz
  have hWtrace := hw.scaledGradient_divergence q p e hz
  dsimp only at hUtrace hWtrace
  change LinearMap.trace ℝ V (fderiv ℝ U z).toLinearMap + _ = _ at hUtrace
  change LinearMap.trace ℝ V (fderiv ℝ W z).toLinearMap + _ = _ at hWtrace
  rw [e.val.left_inv hx] at hUtrace hWtrace
  have hUz : U z = p x • hw.chartGradient q e z := by
    dsimp only [U, z]
    rw [e.val.left_inv hx]
  have hWz : W z = q x • hw.chartGradient p e z := by
    dsimp only [W, z]
    rw [e.val.left_inv hx]
  rw [hUz, hWz] at htrace
  have hLap (r : FunR) := hw.driftLaplacian_apply f r e hz
  rw [e.val.left_inv hx] at hLap
  rw [hLap, hLap, hLap, hw.gradientPair_comm f (p * q), hw.gradientPair_mul_left,
    hw.gradientPair_comm q f, hw.gradientPair_comm p f]
  rw [hw.gradientPair_comm q p] at hWtrace
  linarith only [htrace, hUtrace, hWtrace]

end LeanGeometry.Kahler.IsPositiveForm
