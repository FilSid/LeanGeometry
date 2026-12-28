module

public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Tactic.Linarith

/-! # Positivity and domination before passage to the limit

The inverse time map gives injectivity of the complex differential.
The monotone line pairings then bound each finite rescaled metric
above by the initial metric.
-/

public section
namespace LeanGeometry.Kahler

open Filter KAWA Matrix Complex
open scoped Topology Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
/-- The rescaled metric is positive definite at every finite time. -/
theorem IsPositiveForm.posDef_rescaledMetricMatrix (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (a : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (t : ℝ) :
    (rescaledMetricMatrix w Φ a e z t).PosDef := by
  let q := achart V (Φ t (e.val.symm z))
  let F := q.val ∘ Φ t ∘ e.val.symm
  let P := e.val ∘ Φ (-t) ∘ q.val.symm
  have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  have hf : F z ∈ q.val.target := q.val.map_source hq
  have hp : Φ (-t) (q.val.symm (F z)) ∈ e.val.source := by
    rw [show q.val.symm (F z) = _ from q.val.left_inv hq, Function.comp_apply, ← Φ.map_add,
      neg_add_cancel, Φ.map_zero_apply]
    exact e.val.map_target hz
  have hc : Continuous (Φ t) := Φ.continuous continuous_const continuous_id
  have he : P ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.eventually_mem hz,
      (hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
        (q.val.open_source.eventually_mem hq)] with y hy hy'
    change e.val (Φ (-t) (q.val.symm (q.val (Φ t (e.val.symm y))))) = y
    rw [q.val.left_inv (show Φ t (e.val.symm y) ∈ q.val.source from hy'), ← Φ.map_add,neg_add_cancel, Φ.map_zero_apply,e.val.right_inv hy]
  have hP : DifferentiableAt ℂ P (F z) := hd (-t) q e _ hf hp
  have hF : DifferentiableAt ℂ F z := hd t e q _ hz hq
  have hL : Function.LeftInverse (fderiv ℂ P (F z)) (fderiv ℂ F z) := by
    intro v
    change ((fderiv ℂ P (F z)).comp (fderiv ℂ F z)) v = v
    rw [← fderiv_comp z hP hF, he.fderiv_eq, fderiv_id]
    rfl
  let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
  have hJ : Function.Injective J.mulVec := by
    intro u v huv
    apply hL.injective
    exact (LinearMap.toMatrix'_mulVec _ u).symm.trans (huv.trans (LinearMap.toMatrix'_mulVec _ v))
  exact ((hw.posDef q hf).conjTranspose_mul_mul_same hJ).smul (Real.exp_pos _)

/-- The initial metric bounds each rescaled metric at nonnegative time. -/
theorem posSemidef_metricMatrix_sub_rescaled (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hm : ∀ v : V, Antitone (fun t ↦ Real.exp (-2 * a * t) *
      pullbackPairing w (Φ t) e z v (I • v))) {t : ℝ} (ht : 0 ≤ t) :
    (metricMatrix w e z - rescaledMetricMatrix w Φ a e z t).PosSemidef := by
  have hA := (metricMatrix_isHermitian w e hz).sub (rescaledMetricMatrix_eval w Φ a e z t).1
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun v ↦ Complex.nonneg_iff.mpr ⟨?_,
    (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hA v v)).symm⟩
  have h := hm v ht
  simp only [mul_zero, Real.exp_zero, one_mul, pullbackPairing_zero w Φ e hz,
    metricMatrix_eval w e hz, (rescaledMetricMatrix_eval w Φ a e z t).2, mulVec_smul,
    dotProduct_smul, smul_eq_mul, I_mul_im] at h
  rw [sub_mulVec,dotProduct_sub,sub_re]
  linarith

end LeanGeometry.Kahler
