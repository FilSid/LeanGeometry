module

public import LeanGeometry.Geometry.Kahler.SubmersionVertical
public import LeanGeometry.Geometry.Kahler.HorizontalFormKernel

/-! # Vanishing of the vertical component

The raised tensor is an orthogonal projection at the point of the
calculation. The coordinate identities do not require an orthonormal frame.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Matrix
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- The orthogonal complement of the vertical kernel is the fixed
space of the projection. -/
theorem IsPositiveForm.raised_fixed_iff_orthogonal (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    P ^ 2 = P → (P *ᵥ S u = S u ↔
      ∀ t : E, P *ᵥ S t = 0 → chartRealMetric w e y u t = 0) := by
  intro P hP
  constructor
  · intro h t ht
    have he := hw.chartRealMetric_raised_eq_zero_of_mulVec_eq_zero b e hy u t ht
    rwa [h, ContinuousLinearEquiv.apply_symm_apply] at he
  intro h
  rw [← hw.chartRealMetric_sub_kernel_iff b e hy]
  intro t
  have ht : P *ᵥ S (t - T (P *ᵥ S t)) = 0 := by
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply, mulVec_sub, mulVec_mulVec, ← sq, hP,
      sub_self]
  have he := h _ ht
  rw [map_sub, chartRealMetric_symm w e hy u (T _), hw.chartRealMetric_raised b e hy,
    chartRealMetric_symm b e hy] at he
  change realMetricPairing (w.val e (S y) - b.val e (S y)) u t = 0
  rw [map_sub, _root_.sub_apply, _root_.sub_apply]
  exact he

/-- The full normal projection form of O'Neill's formula for arbitrary
local horizontal fields. A vertical vector is annihilated by the
differential of the map defining the base tensor. -/
theorem IsPositiveForm.chartRealCovDeriv_sub_half_bracket_horizontal (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U V : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (U x) t = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (V x) t = 0)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : E → B} {k : B → B →L[ℝ] B →L[ℝ] ℝ}
    (hk : DifferentiableAt ℝ k (F y)) (hs : ∀ u v, k (F y) u v = k (F y) v u)
    (hf : ContDiffAt ℝ 2 F y)
    (hp : ∀ᶠ x in 𝓝 y, ∀ u v, chartRealMetric b e x u v =
      k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    let D := chartRealCovDeriv w e V y (U y)
    let L := fderiv ℝ V y (U y) - fderiv ℝ U y (V y)
    P ^ 2 = P → (∀ t, P *ᵥ S t = 0 → fderiv ℝ F y t = 0) →
      P *ᵥ S (D - (1 / 2 : ℝ) • L) = S (D - (1 / 2 : ℝ) • L) := by
  intro P D L hP hD
  refine (hw.raised_fixed_iff_orthogonal b e hy _ hP).mpr ?_
  intro t ht
  rw [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  exact sub_eq_zero.mpr
    (hw.chartRealCovDeriv_vertical_of_pullback b e hy hu hv hU hV hk hs hf hp t (hD t ht))

end LeanGeometry.Kahler
