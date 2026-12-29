module

public import LeanGeometry.Geometry.Kahler.HorizontalHessianTrace
public import LeanGeometry.Geometry.Kahler.HorizontalHessianAverage
import LeanGeometry.Geometry.Kahler.GradientComposition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! # The real Hessian of the smooth limit primitive

For Xu–Zhang §3, the limiting complex form gives a projection of fixed
rank. Its action on the soliton gradient supplies the drift term for the
limit primitive. The weighted Bochner equality and the rotation average
then identify its full real Hessian in every chart.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Matrix
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem pairing_of_projection (hw : IsPositiveForm w) (f G p : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (h : let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
         P ^ 2 = P ∧ hw.chartGradient G e z = P *ᵥ hw.chartGradient f e z) :
    hw.gradientPair G f (e.val.symm z) = hw.gradientSq G (e.val.symm z) := by
  let A := metricMatrix w e z
  let B := metricMatrix (ddC n X p) e z
  let P := A⁻¹ * B
  have hAP : A * P = B := A.mul_nonsing_inv_cancel_left _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hw.posDef e hz).isUnit)
  have hPA : Pᴴ * A = B := by
    simpa only [conjTranspose_mul, (metricMatrix_isHermitian w e hz).eq,
      (metricMatrix_isHermitian (ddC n X p) e hz).eq, A, B] using
      congrArg Matrix.conjTranspose hAP
  have hBP : B * P = B := by
    have hp : P ^ 2 = P := h.1
    rw [← hAP, Matrix.mul_assoc, ← sq, hp]
  rw [hw.gradientPair_apply G f e hz, ← hw.chartGradient_pairing G e hz,
    hw.gradientSq_apply G e hz, metricMatrix_eval w e hz, metricMatrix_eval w e hz]
  have hg : hw.chartGradient G e z = P *ᵥ hw.chartGradient f e z := h.2
  rw [hg, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, star_mulVec,
    ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hPA,
    mulVec_mulVec, hBP]

/-- In the smooth limit, the real covariant derivative of the primitive's
gradient acts by the horizontal projection on every real tangent vector. -/
theorem IsKahlerRicciShrinker.chartRealCovDeriv_eq_projection_of_limit [T3Space X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (v : E) :
    chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
      T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v) := by
  have hL (x : X) :
      hs.positive.driftLaplacian f p x = 2 * (d : ℝ) - 2 * a * p x := by
    let r := achart V x
    have hx : x ∈ r.val.source := mem_chart_source _ _
    have hz := r.val.map_source hx
    obtain ⟨hi, ht, hg⟩ := hP r _ hz
    have he := pairing_of_projection hs.positive f G p r hz ⟨hi, hg⟩
    rw [r.val.left_inv hx] at he
    have hd : HasDerivAt (fun t : ℝ ↦ t / a) (1 / a) (G x) :=
      (hasDerivAt_id' (G x)).div_const a
    have hq : ⇑p =ᶠ[𝓝 x] (fun t : ℝ ↦ t / a) ∘ G := Eventually.of_forall hp
    have hl := hs.positive.driftLaplacian_apply f p r hz
    rw [r.val.left_inv hx, ht, Complex.natCast_re] at hl
    rw [hl, hs.positive.gradientPair_comm f p,
      hs.positive.gradientPair_comp_left G f p hq hd, he, hG, hp]
    ring
  have hE := hs.positive.gradientSq_of_scaled_limit G p hs.scale_pos hp hG
  have hh := hs.chartRealCovDeriv_gradient_trace_sq p hE hL e hy
  let A := metricMatrix w e (S y)
  let B := metricMatrix (ddC n X p) e (S y)
  let M := A⁻¹ * B
  let P : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap ((T).toLinearEquiv.conj (M.mulVecLin.restrictScalars ℝ))
  have hAP : A * M = B := A.mul_nonsing_inv_cancel_left _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hs.positive.posDef e hy).isUnit)
  refine hs.positive.chartRealCovDeriv_gradient_eq_of_trace p e hy P ?_ ?_ ?_ v
  · intro u
    have hi : M ^ 2 = M := (hP e _ hy).1
    change T (M *ᵥ S (T (M *ᵥ S u))) = T (M *ᵥ S u)
    rw [ContinuousLinearEquiv.symm_apply_apply, mulVec_mulVec, ← sq, hi]
  · intro u q
    rw [chartRealMetric_symm w e hy, chartRealMetric_symm (ddC n X p) e hy]
    change chartRealMetric w e y q (T (M *ᵥ S u)) = _
    simp only [chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [metricMatrix_eval w e hy, metricMatrix_eval (ddC n X p) e hy,
      mulVec_smul, mulVec_mulVec, hAP, mulVec_smul]
  · dsimp only at hh ⊢
    rw [hh, hs.positive.chartRealCovDeriv_gradient_trace f p e hy,
      hs.positive.driftLaplacian_apply f p e hy, sub_add_cancel, (hP e _ hy).2.1,
      Complex.natCast_re]

end LeanGeometry.Kahler
