module

public import LeanGeometry.Geometry.Kahler.PrimitiveOrder
public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanGeometry.Geometry.Kahler.HomogeneousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Homogeneous differentials in a rescaled pullback metric

For a homogeneous function of weight λ, the gradient growth exponent
λ/a − 1 exactly compensates the different scalings of the function and
the metric. The argument only uses an upper bound for the gradient
energy of the potential along its flow.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set Matrix
open scoped ContDiff Manifold Topology ComplexOrder

private theorem rescale_rpow {a l t u v G C D : ℝ} (ha : 0 < a) (hl : a ≤ l)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : v ≤ Real.exp (2 * a * t) * u) (hG : 0 ≤ G)
    (hC : 0 ≤ C) (hd : (Real.exp (l * t) * D) ^ 2 ≤ C * v ^ (l / a - 1) * G) :
    D ^ 2 ≤ C * u ^ (l / a - 1) * (Real.exp (-2 * a * t) * G) := by
  have hr : 0 ≤ l / a - 1 := sub_nonneg.mpr ((one_le_div ha).mpr hl)
  have hh := Real.rpow_le_rpow hv he hr
  rw [Real.mul_rpow (Real.exp_pos _).le hu, ← Real.exp_mul] at hh
  have heq : Real.exp (2 * a * t * (l / a - 1)) =
      Real.exp (l * t) ^ 2 * Real.exp (-2 * a * t) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [heq] at hh
  apply le_of_mul_le_mul_left _ (show 0 < Real.exp (l * t) ^ 2 by positivity)
  rw [← mul_pow]
  exact hd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) hG).trans_eq
    (by ring))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- An affine upper bound on the gradient energy bounds the growth
of the same shifted potential along a forward gradient flow. -/
theorem potential_le_exp_mul (hw : IsPositiveForm w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b : ℝ} (hb : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b))
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    f (Φ t x) + b ≤ Real.exp (2 * a * t) * (f x + b) := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ f (Φ u x)) (hw.gradientSq f (Φ s x)) s := by
    let e := achart V (Φ s x)
    have hx : Φ s x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have h := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      s ((hγ x s (mem_univ _)).2 e hx)
    rw [← hw.chartGradient_pairing f e hz, ← hw.gradientSq_apply f e hz, e.val.left_inv hx] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [(hγ x s (mem_univ _)).1.eventually
      (e.val.open_source.eventually_mem hx)] with u hu
    exact congrArg f (e.val.left_inv hu).symm
  let H := fun s ↦ Real.exp (-(2 * a * s)) * (f (Φ s x) + b)
  have hH (s : ℝ) : HasDerivAt H (Real.exp (-(2 * a * s)) *
      (hw.gradientSq f (Φ s x) - 2 * a * (f (Φ s x) + b))) s := by
    convert ((hasDerivAt_id' s).const_mul (2 * a)).neg.exp.mul ((hd s).add_const b) using 1
    simp only [Pi.neg_apply]
    ring
  have hanti : Antitone H := antitone_of_hasDerivAt_nonpos hH fun s ↦
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hb _))
  have h := hanti ht
  dsimp only [H] at h
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul, Φ.map_zero_apply, Real.exp_neg] at h
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h

/-- Integrate a coordinate weight along the gradient flow. -/
theorem homogeneous_flow_eq (hw : IsPositiveForm w) {f : FunR} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {h : X → ℂ} (hh : ∀ (e : Chart n X) z, z ∈ e.val.target →
      DifferentiableAt ℂ (h ∘ e.val.symm) z) {l : ℝ}
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (l : ℂ) * h (e.val.symm z))
    (t : ℝ) (x : X) : h (Φ t x) = (Real.exp (l * t) : ℂ) * h x := by
  rw [Complex.ofReal_exp, Complex.ofReal_mul]
  apply eq_cexp_mul_of_hasDerivAt Φ
  intro y
  let e := achart V (Φ 0 y)
  have hy : Φ 0 y ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hy
  have hd := ((hh e _ hz).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    0 ((hγ y 0 (mem_univ _)).2 e hy)
  have hwgt := hl e _ hz
  rw [e.val.left_inv hy, Φ.map_zero_apply] at hwgt
  simp only [ContinuousLinearMap.coe_restrictScalars', Φ.map_zero_apply] at hd
  rw [← hwgt]
  apply hd.congr_of_eventuallyEq
  filter_upwards [(hγ y 0 (mem_univ _)).1.eventually
    (e.val.open_source.eventually_mem hy)] with s hs
  exact congrArg h (e.val.left_inv hs).symm

/-- A pointwise bound for the differential of one homogeneous function
in the original metric gives a uniform bound in all the rescaled metrics. -/
theorem homogeneous_differential_le (hw : IsPositiveForm w) {f : FunR} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    {h : X → ℂ} (hh : ∀ (e : Chart n X) z, z ∈ e.val.target →
      DifferentiableAt ℂ (h ∘ e.val.symm) z) {a b l C : ℝ} (ha : 0 < a) (hl : a ≤ l)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (l : ℂ) * h (e.val.symm z))
    (hpos : ∀ x, 0 ≤ f x + b) (hb : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b))
    (hC : 0 ≤ C) (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      ‖fderiv ℂ (h ∘ e.val.symm) z v‖ ^ 2 ≤ C * (f (e.val.symm z) + b) ^ (l / a - 1) *
        (star v ⬝ᵥ (metricMatrix w e z *ᵥ v)).re)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) {t : ℝ} (ht : 0 ≤ t) :
    ‖fderiv ℂ (h ∘ e.val.symm) z v‖ ^ 2 ≤ C * (f (e.val.symm z) + b) ^ (l / a - 1) *
      (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re := by
  let x := e.val.symm z
  let q := achart V (Φ t x)
  let P := q.val ∘ Φ t ∘ e.val.symm
  let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
  let u := fderiv ℂ P z v
  have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  have hy : P z ∈ q.val.target := q.val.map_source hq
  have he : (h ∘ q.val.symm) ∘ P =ᶠ[𝓝 z] fun y ↦
      (Real.exp (l * t) : ℂ) * (h ∘ e.val.symm) y := by
    have hc : Continuous (Φ t) := Φ.continuous continuous_const continuous_id
    filter_upwards [(hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)] with y hy'
    change h (q.val.symm (q.val (Φ t (e.val.symm y)))) = _
    rw [q.val.left_inv (show Φ t (e.val.symm y) ∈ q.val.source from hy'),
      hw.homogeneous_flow_eq Φ hγ hh hwgt]
    rfl
  have hg := ((hh q _ hy).hasFDerivAt.comp z (hΦ t e q z hz hq).hasFDerivAt).congr_of_eventuallyEq
    he.symm
  have hder := hg.unique ((hh e _ hz).hasFDerivAt.const_mul (Real.exp (l * t) : ℂ))
  have hder' := congrArg (fun D : V →L[ℂ] ℂ ↦ D v) hder
  change fderiv ℂ (h ∘ q.val.symm) (P z) u =
    (Real.exp (l * t) : ℂ) * fderiv ℂ (h ∘ e.val.symm) z v at hder'
  have hbound := hd q _ hy u
  rw [hder', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show q.val.symm (P z) = Φ t x from q.val.left_inv hq] at hbound
  have hJ : ∀ w : V, J *ᵥ w = fderiv ℂ P z w := LinearMap.toMatrix'_mulVec _
  have hmat : (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re =
      Real.exp (-2 * a * t) * (star u ⬝ᵥ (metricMatrix w q (P z) *ᵥ u)).re := by
    change (star v ⬝ᵥ ((Real.exp (-2 * a * t) • (Jᴴ * metricMatrix w q (P z) * J)) *ᵥ v)).re = _
    rw [smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) Jᴴ, ← star_mulVec, hJ]
  rw [hmat]
  exact rescale_rpow ha hl (hpos _) (hpos _) (hw.potential_le_exp_mul f Φ hγ hb x ht)
    (Complex.nonneg_iff.mp ((hw.posDef q hy).posSemidef.dotProduct_mulVec_nonneg u)).1 hC hbound

end LeanGeometry.Kahler.IsPositiveForm
