module

public import LeanGeometry.Geometry.Kahler.MatrixFlowVolume
public import LeanGeometry.Geometry.Kahler.FlowDensity
import LeanGeometry.Geometry.Kahler.DriftContinuity
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # A common relative volume on every chart of a gradient flow

The transported density on the total space is independent of the
chart. The free normalization b will account for collapsing vertical
volume in a fibration.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set Real Function
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The normalized determinant of the transported metric is a positive
continuous cocycle on the original manifold. Its rate uses the trace
of the complex Hessian at the moving point. -/
theorem IsPositiveForm.exists_transported_volume (hw : IsPositiveForm w)
    (f : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (a b : ℝ) :
    let Q := fun x ↦ 2 * (preferredTrace w (ddC n X f).val x - n * a + b)
    ∃ ρ : ℝ → X → ℝ, Continuous (uncurry ρ) ∧
      (∀ t x, ρ t x = exp (∫ s in 0..t, Q (Φ s x))) ∧
      (∀ t x, 0 < ρ t x) ∧ (∀ x, ρ 0 x = 1) ∧
      (∀ t s x, ρ (t + s) x = ρ t (Φ s x) * ρ s x) ∧
      (∀ t x, HasDerivAt (fun s ↦ ρ s x) (Q (Φ t x) * ρ t x) t) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t,
        exp (2 * b * t) * (rescaledMetricMatrix w Φ a e z t).det.re =
          ρ t (e.val.symm z) * (metricMatrix w e z).det.re := by
  intro Q
  have hc : Continuous Q := by
    have h := ((hw.driftLaplacian_continuous f f).add (hw.gradientPair_continuous f f)).add
      (continuous_const (y := 2 * (b - n * a)))
    apply h.congr
    intro x
    change 2 * preferredTrace w (ddC n X f).val x - hw.gradientPair f f x +
      hw.gradientPair f f x + 2 * (b - n * a) = Q x
    dsimp only [Q]
    ring
  obtain ⟨ρ,hρ,he,hp,h₀,hadd,hd,hu⟩ := exists_flow_density Φ hc
  refine ⟨ρ,hρ,he,hp,h₀,hadd,hd,fun e z hz t ↦ ?_⟩
  let M := rescaledMetricMatrix w Φ a e z
  have h0 : metricMatrix w e z = M 0 := by
    refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
    simpa only [mul_zero,exp_zero,one_mul,pullbackPairing_zero w Φ e hz] using
      (rescaledMetricMatrix_eval w Φ a e z 0).2 u v
  let u := fun s ↦ exp (2 * b * s) * (M s).det.re
  have H (s : ℝ) : HasDerivAt u (Q (Φ s (e.val.symm z)) * u s) s := by
    convert ((hasDerivAt_id' s).const_mul (2 * b)).exp.mul
      (hw.hasDerivAt_rescaledMetricMatrix_det f Φ hγ hreg a e hz s) using 1
    dsimp only [Q,u,M]
    ring
  have h := hu _ u H t
  rw [h0]
  simpa only [u,mul_zero,exp_zero,one_mul] using h

end LeanGeometry.Kahler
