module

public import LeanGeometry.Geometry.Kahler.HorizontalHessianFlowIsometry
public import LeanGeometry.Geometry.Kahler.FlowPairing
public import Mathlib.Analysis.SpecialFunctions.Exp
import LeanGeometry.Geometry.Kahler.RescaledPotential
import LeanGeometry.Geometry.Kahler.ConeMetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Pullback of the metric by the limit gradient flow

Along a holomorphic gradient flow on which the potential has weight two,
the pullback of its complex Hessian has weight two as well. Integrating
the metric variation gives the exact change of the ambient metric.
When the raised Hessian is a projection, the flow intertwines it and
dilates the horizontal directions by the exponential of time.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Real Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The change of the metric along the flow is the complex Hessian of
the homogeneous potential times the squared dilation minus one. -/
theorem IsPositiveForm.pullbackPairing_of_homogeneous (hw : IsPositiveForm w)
    (p : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Φ t x) univ)
    (hp : ∀ t x, p (Φ t x) = exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) (t : ℝ) :
    pullbackPairing w (Φ t) e z u v =
      w.val e z ![u,v] + (exp (2 * t) - 1) * (ddC n X p).val e z ![u,v] := by
  let c := (ddC n X p).val e z ![u,v]
  have h (s : ℝ) :
      HasDerivAt (fun r ↦ pullbackPairing w (Φ r) e z u v - exp (2 * r) * c) 0 s := by
    let q := achart V (Φ s (e.val.symm z))
    have hq : Φ s (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
    have hb : pullbackPairing (ddC n X p) (Φ s) e z u v = exp (2 * s) * c :=
      (pullback_eq_smul_of_potential (f := p) rfl (Φ s)
        (Φ.continuous continuous_const continuous_id) (hp s) e q hz hq (hd s e q z hz hq).1).2 u v
    convert (hw.hasDerivAt_pullbackPairing p Φ hγ hd e hz u v s).sub
      (((hasDerivAt_id' s).const_mul 2).exp.mul_const c) using 1
    rw [hb]
    ring
  have he := is_const_of_deriv_eq_zero (fun s ↦ (h s).differentiableAt)
    (fun s ↦ (h s).deriv) t 0
  rw [mul_zero, exp_zero, one_mul, pullbackPairing_zero w Φ e hz] at he
  rw [sub_eq_iff_eq_add.mp he]
  unfold c
  ring

/-- On the actual gradient flow, the differential intertwines the projections
and is an isometry after removing the horizontal scale factor. -/
theorem IsPositiveForm.exists_isometry_of_homogeneous (hw : IsPositiveForm w)
    (p : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Φ t x) univ)
    (hp : ∀ t x, p (Φ t x) = exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (t : ℝ) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : Φ t (e.val.symm z) ∈ q.val.source)
    (hP : let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          P ^ 2 = P) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
    let Q := (metricMatrix w q (F z))⁻¹ * metricMatrix (ddC n X p) q (F z)
    J * P = Q * J ∧
      ∃ L : V →L[ℝ] V,
        (∀ v, w.val q (F z) ![L v, Complex.I • L v] = w.val e z ![v, Complex.I • v]) ∧
        ∀ v, fderiv ℂ F z v = L (exp t • (P *ᵥ v) + (v - P *ᵥ v)) := by
  let F := q.val ∘ Φ t ∘ e.val.symm
  have hc : Continuous (Φ t) := Φ.continuous continuous_const continuous_id
  have hF : ContDiffAt ℂ 2 F z := (hd t e q z hz hq).1
  have hsq : exp t ^ 2 = exp (2 * t) := by rw [sq, ← exp_add, two_mul]
  refine hw.exists_isometry_of_projection_pullback (ddC n X p) e q hz (q.val.map_source hq)
    (fderiv ℂ F z) (exp_ne_zero t) hP ?_ ?_
  · intro u v
    have h := hw.pullbackPairing_of_homogeneous p Φ hγ hp hd e hz u v t
    rw [pullbackPairing_apply w hc e q hz hq (hF.differentiableAt two_ne_zero)] at h
    rw [hsq]
    exact h
  · intro u v
    rw [hsq]
    exact (pullback_eq_smul_of_potential (f := p) rfl (Φ t) hc (hp t) e q hz hq hF).2 u v

end LeanGeometry.Kahler
