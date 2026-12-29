module

public import LeanGeometry.Geometry.Kahler.DiracBochnerOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Metric and weighted volume under a local holomorphic isometry

The real alternating pairing determines the Hermitian matrix, including for
a pullback between different dimensions. In equal dimensions positivity of the
source implies invertibility of the complex Jacobian. Its squared determinant
norm supplies the additive correction to the chart log weight. Taking the map
to be the identity gives the overlap formula.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped ContDiff Topology Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {z : Fin n → ℂ}

/-- Recover the matrix pullback from the equality of real alternating pairings. -/
theorem metricMatrix_eq_of_form_pullback {m : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (Fin m → ℂ) Y] {b : ↥(closedForms m Y)} (e : Chart n X) (q : Chart m Y)
    {t : Fin m → ℂ} (ht : t ∈ q.val.target) (L : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ))
    (h : ∀ u v, w.val e z ![u, v] = b.val q t ![L u, L v]) :
    let J := LinearMap.toMatrix' L.toLinearMap
    metricMatrix w e z = Jᴴ * metricMatrix b q t * J := by
  intro J
  have hJ : ∀ v, J *ᵥ v = L v := LinearMap.toMatrix'_mulVec _
  refine metricMatrix_eq_of_eval w e fun u v ↦ ?_
  rw [h, metricMatrix_eval b q ht, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ]

namespace IsPositiveForm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    {b : ↥(closedForms n Y)} {f : X → ℝ} {g : Y → ℝ} {F : X → Y}

/-- A pointwise matrix pullback with matching potential values determines
the log weight and forces the change of basis to be invertible. -/
theorem chartLogWeight_of_pullback (hw : IsPositiveForm w) (e : Chart n X) (q : Chart n Y)
    (hz : z ∈ e.val.target) {t : Fin n → ℂ} (hf : g (q.val.symm t) = f (e.val.symm z))
    {J : Matrix (Fin n) (Fin n) ℂ}
    (hM : metricMatrix w e z = Jᴴ * metricMatrix b q t * J) :
    IsUnit J ∧ chartLogWeight w f e z =
      chartLogWeight b g q t + Real.log (Complex.normSq J.det) := by
  have hd : (metricMatrix w e z).det =
      (Complex.normSq J.det : ℂ) * (metricMatrix b q t).det := by
    rw [hM, det_mul, det_mul, det_conjTranspose, Complex.star_def,
      Complex.normSq_eq_conj_mul_self]
    exact mul_right_comm _ _ _
  have hp := (hw.det_pos e hz).ne'
  rw [hd, Complex.re_ofReal_mul] at hp
  have hn := left_ne_zero_of_mul hp
  refine ⟨(Matrix.isUnit_iff_isUnit_det J).mpr (isUnit_iff_ne_zero.mpr ?_), ?_⟩
  · exact fun h ↦ hn (by rw [h, map_zero])
  · rw [chartLogWeight, chartLogWeight, hf, hd, Complex.re_ofReal_mul,
      Real.log_mul hn (right_ne_zero_of_mul hp), add_comm, add_sub_right_comm]

/-- A potential-preserving holomorphic isometry has an invertible Jacobian
and transforms the metric and log weight in the chosen pair of charts. -/
theorem chartLogWeight_isometry (hw : IsPositiveForm w) (e : Chart n X) (q : Chart n Y)
    (hz : z ∈ e.val.target) (hq : F (e.val.symm z) ∈ q.val.source)
    (hc : ContinuousAt F (e.val.symm z)) (hf : ∀ x, g (F x) = f x)
    (hi : ∀ y, y ∈ e.val.target → F (e.val.symm y) ∈ q.val.source →
      let H := q.val ∘ F ∘ e.val.symm
      ContDiffAt ℂ ω H y ∧ ∀ u v, w.val e y ![u, v] =
        b.val q (H y) ![fderiv ℂ H y u, fderiv ℂ H y v]) :
    let H := q.val ∘ F ∘ e.val.symm
    let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ H y).toLinearMap
    ContDiffAt ℂ ω H z ∧ IsUnit (J z) ∧
      metricMatrix w e z = (J z)ᴴ * metricMatrix b q (H z) * J z ∧
      ∀ᶠ y in 𝓝 z, chartLogWeight w f e y =
        chartLogWeight b g q (H y) + Real.log (Complex.normSq (J y).det) := by
  intro H J
  have hm (y) (hy : y ∈ e.val.target) (hqy : F (e.val.symm y) ∈ q.val.source) :
      metricMatrix w e y = (J y)ᴴ * metricMatrix b q (H y) * J y :=
    metricMatrix_eq_of_form_pullback e q (q.val.map_source hqy) (fderiv ℂ H y)
      (hi y hy hqy).2
  have hf' (y) (hqy : F (e.val.symm y) ∈ q.val.source) :
      g (q.val.symm (H y)) = f (e.val.symm y) :=
    (congrArg g (q.val.left_inv hqy)).trans (hf _)
  refine ⟨(hi z hz hq).1, (hw.chartLogWeight_of_pullback e q hz (hf' z hq) (hm z hz hq)).1,
    hm z hz hq, ?_⟩
  filter_upwards [e.val.open_target.eventually_mem hz,
    (hc.comp (e.val.continuousAt_symm hz)).eventually (q.val.open_source.eventually_mem hq)]
    with y hy hqy
  exact (hw.chartLogWeight_of_pullback e q hy (hf' y hqy) (hm y hy hqy)).2

/-- The log weight changes by the log squared norm of the chart Jacobian. -/
theorem chartLogWeight_change [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] (hw : IsPositiveForm w)
    (f : X → ℝ) (e q : Chart n X)
    (hz : z ∈ e.val.target) (hq : e.val.symm z ∈ q.val.source) :
    let H := q.val ∘ e.val.symm
    let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ H y).toLinearMap
    ContDiffAt ℂ ω H z ∧ IsUnit (J z) ∧
      metricMatrix w e z = (J z)ᴴ * metricMatrix w q (H z) * J z ∧
      ∀ᶠ y in 𝓝 z, chartLogWeight w f e y =
        chartLogWeight w f q (H y) + Real.log (Complex.normSq (J y).det) := by
  exact hw.chartLogWeight_isometry (F := id) (b := w) (f := f) (g := f) e q hz hq
    continuousAt_id (fun _ ↦ rfl) fun y hy hqy ↦
      ⟨chart_change_contDiffAt e q hy hqy, w.property.2.2 e q y hy hqy⟩

end IsPositiveForm
end LeanGeometry.Kahler
