module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import Mathlib.Analysis.SpecialFunctions.Exp
import LeanGeometry.Geometry.Kahler.ConeFlow
import LeanGeometry.Geometry.Kahler.ConeMetric
import LeanGeometry.Geometry.Kahler.ConePositivity
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Affine evolution along a Kähler gradient flow

The two evolution identities in Xu–Zhang Corollary 1.4 hold without
the soliton equation. The additive shift of the potential disappears
on taking the complex Hessian. We integrate the pullback variation on
arbitrary pairs of tangent vectors.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set Real Filter
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Solve the affine evolution of a potential along its gradient flow,
retaining the additive constant in the energy law. -/
theorem potential_eq_of_affine_gradientSq (hw : IsPositiveForm w) (f : FunR)
    {a c : ℝ} (ha : a ≠ 0) (hid : ∀ x, hw.gradientSq f x = 2 * a * f x - c)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) :
    (∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * a * f (Φ t x) - c) t) ∧
    ∀ t x, f (Φ t x) = c / (2 * a) + exp (2 * a * t) * (f x - c / (2 * a)) := by
  have hd := hw.hasDerivAt_gradient_flow Φ (fun x t ↦ (hγ x t trivial).2)
    f (fun x ↦ 2 * a * f x - c) (by
      intro e z hz
      rw [← hid, hw.gradientSq_apply f e hz, hw.chartGradient_pairing f e hz])
  have he (x : X) (t : ℝ) :
      HasDerivAt (fun s ↦ f (Φ s x) - c / (2 * a))
        (2 * a * (f (Φ t x) - c / (2 * a))) t := by
    rw [mul_sub, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha)]
    exact (hd x t).sub_const _
  refine ⟨hd,fun t x ↦ ?_⟩
  exact sub_eq_iff_eq_add'.mp
    (Φ.eq_exp_mul_of_hasDerivAt (f := fun y ↦ f y - c / (2 * a)) he x t)

/-- If a potential after a constant shift has weight `2a` under its
holomorphic gradient flow, then the metric variation has this same weight.
Integrating gives the pullback formula at every real time. -/
theorem pullbackPairing_of_shifted_homogeneous (hw : IsPositiveForm w)
    (f : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b : ℝ} (hp : ∀ t x, f (Φ t x) = b + exp (2 * a * t) * (f x - b))
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) (t : ℝ) :
    HasDerivAt (fun s ↦ pullbackPairing w (Φ s) e z u v)
      (2 * (exp (2 * a * t) * (ddC n X f).val e z ![u,v])) t ∧
    a * pullbackPairing w (Φ t) e z u v =
      a * w.val e z ![u,v] + (exp (2 * a * t) - 1) * (ddC n X f).val e z ![u,v] := by
  let p : FunR := f - ContMDiffMap.const b
  have hdd : ddC n X p = ddC n X f := by
    have h₀ : ddC n X (ContMDiffMap.const b) = 0 :=
      ddC_zero_of_locally_constant _ fun _ ↦ Eventually.of_forall fun _ ↦ rfl
    unfold p
    rw [map_sub, h₀]
    exact sub_zero (ddC n X f)
  have he (s : ℝ) (x : X) : p (Φ s x) = exp (2 * a * s) * p x :=
    sub_eq_iff_eq_add'.mpr (hp s x)
  let c := (ddC n X f).val e z ![u,v]
  have h (s : ℝ) : HasDerivAt (fun r ↦ pullbackPairing w (Φ r) e z u v)
      (2 * (exp (2 * a * s) * c)) s := by
    let q := achart V (Φ s (e.val.symm z))
    have hq : Φ s (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
    have hb : pullbackPairing (ddC n X f) (Φ s) e z u v = exp (2 * a * s) * c :=
      (pullback_eq_smul_of_potential hdd (Φ s) (Φ.continuous continuous_const continuous_id)
        (he s) e q hz hq (hd s e q z hz hq).1).2 u v
    rw [← hb]
    exact hw.hasDerivAt_pullbackPairing f Φ hγ hd e hz u v s
  refine ⟨h t, ?_⟩
  have hconst (s : ℝ) :
      HasDerivAt (fun r ↦ a * pullbackPairing w (Φ r) e z u v - exp (2 * a * r) * c) 0 s := by
    convert ((h s).const_mul a).sub
      (((hasDerivAt_id' s).const_mul (2 * a)).exp.mul_const c) using 1
    ring
  have hi := is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
    (fun s ↦ (hconst s).deriv) t 0
  rw [mul_zero, exp_zero, one_mul, pullbackPairing_zero w Φ e hz] at hi
  rw [sub_eq_iff_eq_add.mp hi]
  unfold c
  ring

end LeanGeometry.Kahler.IsPositiveForm
