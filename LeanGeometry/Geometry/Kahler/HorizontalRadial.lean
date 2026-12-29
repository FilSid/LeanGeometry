module

public import LeanGeometry.Geometry.Kahler.HorizontalLeaves
import LeanGeometry.Geometry.Kahler.HorizontalCoordinateRate
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Real pullback formula for the radial potential -/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter Matrix Set
open scoped Topology Manifold ContDiff RealInnerProductSpace

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv d
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- The real bilinear form of the Levi matrix of half the squared
Euclidean norm is the metric pullback, even at critical points. -/
theorem chartRealMetric_ddC_half_sum_norm_sq
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hn : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let F := T ∘ (Z ∘ e.val.symm) ∘ S
    chartRealMetric (ddC n X p) e y u v = ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫ := by
  intro F
  let D := fderiv ℂ (Z ∘ e.val.symm) (S y)
  let J := LinearMap.toMatrix' D.toLinearMap
  have hF (a : E) : fderiv ℝ F y a = T (D (S a)) := by
    have h := (hh e _ hy).differentiableAt (by simp)
    rw [show F = _ from rfl,
      ((T).hasFDerivAt.comp y ((h.hasFDerivAt.restrictScalars ℝ).comp y (S).hasFDerivAt)).fderiv]
    rfl
  have hr (x z : EuclideanSpace ℂ (Fin d)) : ⟪x, z⟫ = (inner ℂ x z).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hJ (s : V(n)) : J *ᵥ s = D s := LinearMap.toMatrix'_mulVec D.toLinearMap s
  rw [hF, hF, hr, EuclideanSpace.inner_eq_star_dotProduct, chartRealMetric,
    realMetricPairing_apply, metricMatrix_eval _ e hy, mulVec_smul, dotProduct_smul,
    smul_eq_mul, I_mul_im, metricMatrix_ddC_half_sum_norm_sq Z hh p hn e hy,
    smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul, ← mulVec_mulVec,
    dotProduct_mulVec (star (S u)) Jᴴ, ← star_mulVec, hJ, hJ, dotProduct_comm (star (D (S u)))]
  change 2 * (1 / 2 * (D (S v) ⬝ᵥ star (D (S u))).re) = (D (S v) ⬝ᵥ star (D (S u))).re
  ring

/-- Horizontal involutivity and total geodesy for the original
radial submersion, before applying Bochner to its coordinates.
Only the projection identity at the point is needed. -/
theorem IsPositiveForm.horizontal_of_half_sum_norm_sq (hw : IsPositiveForm w)
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hn : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U W : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ W y)
    (hU : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (U x) = S (U x))
    (hV : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (W x) = S (W x)) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
    let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
    let D := chartRealCovDeriv w e W y (U y)
    P ^ 2 = P → P *ᵥ S L = S L ∧ P *ᵥ S D = S D := by
  intro P L D hP
  let b := ddC n X p
  let F := T ∘ (Z ∘ e.val.symm) ∘ S
  let k := fun _ : EuclideanSpace ℂ (Fin d) ↦ (innerSL ℝ :
    EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) →L[ℝ] ℝ)
  have he : ∀ᶠ x in 𝓝 y, S x ∈ e.val.target :=
    (S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)
  have hU' := (he.and hU).mono fun x hx ↦
    (hw.chartRealMetric_sub_kernel_iff b e hx.1 (U x)).mpr hx.2
  have hV' := (he.and hV).mono fun x hx ↦
    (hw.chartRealMetric_sub_kernel_iff b e hx.1 (W x)).mpr hx.2
  have hf : ContDiffAt ℝ 2 F y := (T).contDiff.contDiffAt.comp y
    ((((hh e _ hy).restrict_scalars ℝ).of_le (by simp)).comp y (S).contDiff.contDiffAt)
  have hs (u v) : k (F y) u v = k (F y) v u := real_inner_comm v u
  have hpos (u) : k (F y) u u = 0 → u = 0 := by
    intro h
    change ⟪u, u⟫ = 0 at h
    exact inner_self_eq_zero.mp h
  refine ⟨(hw.chartRealMetric_sub_kernel_iff b e hy L).mp
    (closedForm_kernel_bracket (w - b) e hy hu hv hU' hV'), ?_⟩
  exact (hw.chartRealMetric_sub_kernel_iff b e hy D).mp
    (hw.chartRealCovDeriv_horizontal_of_pullback b e hy hu hv hU' hV'
      (differentiableAt_const _) hs hpos hf
      (he.mono fun _ hx ↦ chartRealMetric_ddC_half_sum_norm_sq Z hh p hn e hx) hP)

end LeanGeometry.Kahler
