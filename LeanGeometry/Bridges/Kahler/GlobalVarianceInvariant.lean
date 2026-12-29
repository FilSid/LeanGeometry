module

public import LeanGeometry.Bridges.Kahler.GlobalVarianceEstimate
public import LeanGeometry.Bridges.Kahler.GlobalVarianceOrthogonal
import LeanGeometry.Bridges.Kahler.PrimitiveSmooth
import LeanGeometry.Geometry.Kahler.GradientPairing

/-! # Variance of an invariant observable on a noncompact Kähler manifold

A shifted proper potential with a linear squared-gradient bound supplies
cutoffs. A compact sublevel of a homogeneous function controls the
holomorphic kernel along the gradient flow. The score and the logarithm
of the density ratio need only be invariant infinitesimally.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set Filter MeasureTheory Matrix
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem shifted_energy (hw : IsPositiveForm w) (f : FunR) (b : ℝ) (x : X) :
    hw.gradientSq (f + ContMDiffMap.const b) x = hw.gradientSq f x := by
  let F : FunR := f + ContMDiffMap.const b
  have h (g : FunR) : hw.gradientPair F g x = hw.gradientPair f g x := by
    let e := achart V x
    have hz := e.val.map_source (mem_chart_source V x)
    have he : F ∘ e.val.symm = fun y ↦ (f ∘ e.val.symm) y + b := rfl
    change fderiv ℝ (F ∘ e.val.symm) (e.val x) (hw.chartGradient g e (e.val x)) =
      fderiv ℝ (f ∘ e.val.symm) (e.val x) _
    rw [he, fderiv_fun_add ((smooth_in_chart f e hz).differentiableAt (by simp))
      (differentiableAt_const b), fderiv_const_apply, add_zero]
  change hw.gradientSq F x = _
  rw [← hw.gradientPair_self F, h, hw.gradientPair_comm, h, hw.gradientPair_self]

variable [T2Space X]

attribute [local instance] realEuclideanModel_manifold

private theorem smooth_gradient_flow_slice (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (t : ℝ) : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Φ t) := by
  have h : ContMDiff (realEuclideanModel n) (realEuclideanModel n) ∞ (Φ t) :=
    (hw.contMDiff_gradient_flow f Φ hγ).comp
      ((contMDiff_const (c := t)).prodMk (contMDiff_id (I := realEuclideanModel n)))
  rwa [realEuclideanModel, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left,
    ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right] at h

variable [SigmaCompactSpace X] [PreconnectedSpace X]

/-- The unnormalized variance is controlled by the integral of the curvature cost.
The curvature can be semidefinite, and no assumption on the dimension of the
space of square-integrable holomorphic functions is imposed. -/
theorem variance_le_of_invariant_curvature_slope (hw : IsPositiveForm w) (f : FunR)
    (hf : ∀ c, IsCompact {x | f x ≤ c}) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hen : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (G : X → ℝ) (hG : IsCompact {x | G x ≤ 1})
    (hscale : ∀ t x, G (Φ t x) = Real.exp (2 * a * t) * G x)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (R : X → ℝ) (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := metricMatrix (ricciVolume Ω) e z
      let Q := hw.chartGradient f e z
      P.PosSemidef ∧
      (∀ y, ‖star (barCoeffs (S ∘ e.val.symm) z) ⬝ᵥ y‖ ^ 2 ≤
        R (e.val.symm z) * (star y ⬝ᵥ (P *ᵥ y)).re) ∧
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z (Complex.I • Q) = 0 ∧
      fderiv ℝ (S ∘ e.val.symm) z (Complex.I • Q) = 0) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ := by
  let F : FunR := f + ContMDiffMap.const b
  have hF (c : ℝ) : IsCompact {x | F x ≤ c} := by
    change IsCompact {x | f x + b ≤ c}
    simpa only [le_sub_iff_add_le] using hf (c - b)
  have hg (x : X) : hw.gradientSq F x ≤ 2 * a * F x := by
    dsimp only [F]
    rw [hw.shifted_energy]
    exact hen x
  have hc (t : ℝ) : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, V) (Φ t) := by
    intro x
    rw [mdifferentiableAt_iff, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ]
    let e := achart V x
    let q := achart V (Φ t x)
    have hx : x ∈ e.val.source := mem_chart_source V x
    have hq : Φ t (e.val.symm (e.val x)) ∈ q.val.source := by
      rw [e.val.left_inv hx]
      exact mem_chart_source V _
    exact ⟨(Φ.continuous_toFun t).continuousAt,
      (hreg t e q _ (e.val.map_source hx) hq).1.differentiableAt two_ne_zero⟩
  have hd (x : X) := h (achart V x) _ ((achart V x).val.map_source (mem_chart_source V x))
  refine hw.variance_le_of_curvature_slope_smooth_orthogonal Ω F hF ha.le hg S hS
    (hw.integral_centered_eq_zero_of_gradient_flow f hf ha F hF hg Φ hγ
      (hw.smooth_gradient_flow_slice f Φ hγ) hc G hG hscale Ω
      (fun x ↦ (hd x).2.2.1) S hS (fun x ↦ (hd x).2.2.2))
    R hR hr (fun x ↦ (hd x).1) ?_
  intro x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hp := (h e _ (e.val.map_source hx)).2.1
  rw [e.val.left_inv hx] at hp
  exact hp

end LeanGeometry.Kahler.IsPositiveForm
