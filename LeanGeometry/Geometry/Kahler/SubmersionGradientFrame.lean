module

public import LeanGeometry.Geometry.Kahler.GradientPairing
public import LeanGeometry.Geometry.Kahler.RealMetric
import LeanGeometry.Geometry.Kahler.ProjectionCutoff
import LeanGeometry.Geometry.Kahler.ShrinkerRealConnection
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Coordinate gradients of a holomorphic Riemannian submersion

For Xu–Zhang, proof of Theorem 1.2, take the source to be the preimage
of a flat coordinate neighborhood of the regular base. The mixed metric
identity identifies lifts of coordinate vectors with gradients of the
real coordinate functions. The imaginary gradients follow by rotation.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex
open scoped Manifold ContDiff RealInnerProductSpace

local notation "V(" k ")" => (Fin k → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

private theorem inner_single_re (u : V(d)) (i : Fin d) :
    ⟪euclideanModelEquiv d u, euclideanModelEquiv d (Pi.single i 1)⟫ = (u i).re := by
  have hr (x y : EuclideanSpace ℂ (Fin d)) : ⟪x, y⟫ = (inner ℂ x y).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hr, EuclideanSpace.inner_eq_star_dotProduct]
  change (Pi.single i 1 ⬝ᵥ star u).re = _
  rw [single_dotProduct, one_mul, Pi.star_apply, Complex.star_def, conj_re]

private theorem chartGradient_eq_of_pairing (hw : IsPositiveForm w) (f : FunR)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (v : V(n))
    (h : ∀ u, realMetricPairing (w.val e z) (T u) (T v) = fderiv ℝ (f ∘ e.val.symm) z u) :
    hw.chartGradient f e z = v := by
  have hy : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  apply (T).injective
  apply (hw.chartRealMetric_invertible e hy).injective
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [chartRealMetric_symm w e hy (T v)]
  obtain ⟨b,rfl⟩ := (T).surjective u
  rw [chartRealMetric, ContinuousLinearEquiv.symm_apply_apply, h,
    realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, hw.chartGradient_pairing _ e hz]

private theorem chartGradient_im (hw : IsPositiveForm w) (s r : FunR)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (h : ∀ v, fderiv ℝ (r ∘ e.val.symm) z (I • v) = fderiv ℝ (s ∘ e.val.symm) z v) :
    hw.chartGradient r e z = I • hw.chartGradient s e z := by
  have hy : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  apply chartGradient_eq_of_pairing hw r e hz
  intro u
  obtain ⟨v, rfl⟩ : ∃ v : V(n), u = I • v :=
    ⟨-I • u, by rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]⟩
  have ht := chartRealMetric_rotate w e hy (T v) (T (hw.chartGradient s e z))
  rw [chartRealMetric_symm w e hy (T v)] at ht
  rw [show T (I • v) = I • T v from rfl,
    show T (I • hw.chartGradient s e z) = I • T (hw.chartGradient s e z) from rfl, h]
  simp only [chartRealMetric, ContinuousLinearEquiv.symm_apply_apply] at ht
  rw [ht, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, hw.chartGradient_pairing _ e hz]

/-- The real and imaginary coordinates of a holomorphic Riemannian submersion
to complex Euclidean space have orthonormal gradients. The real gradients
lift the coordinate vectors, and the imaginary ones are their rotations.
Only surjectivity on the sets satisfying the mixed metric identity is needed. -/
theorem IsPositiveForm.exists_gradient_frame_of_holomorphic_submersion
    (hw : IsPositiveForm w) (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hiso : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      ∃ H : Set V(n), (∀ u v, v ∈ H → realMetricPairing (w.val e z) (T u) (T v) =
        ⟪euclideanModelEquiv d (D u), euclideanModelEquiv d (D v)⟫) ∧
        Set.SurjOn D H Set.univ) :
    ∃ s r : Fin d → FunR,
      (∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ)) ∧
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z) ∧
      (∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hw.gradientPair (r i) (r j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hw.gradientPair (s i) (r j) x = 0) ∧
      ∀ i (e : Chart n X) z, z ∈ e.val.target →
        fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1 := by
  let R (i : Fin d) : V(d) →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.proj i)
  let A (i : Fin d) : V(d) →L[ℝ] ℝ := imCLM.comp (ContinuousLinearMap.proj i)
  let s : Fin d → FunR :=
    fun i ↦ ⟨R i ∘ Z, contMDiff_comp_projection Z _ (R i).contDiff hh⟩
  let r : Fin d → FunR :=
    fun i ↦ ⟨A i ∘ Z, contMDiff_comp_projection Z _ (A i).contDiff hh⟩
  have ds (i) (e : Chart n X) z (hz : z ∈ e.val.target) (u : V(n)) :
      fderiv ℝ (s i ∘ e.val.symm) z u = (fderiv ℂ (Z ∘ e.val.symm) z u i).re :=
    DFunLike.congr_fun ((R i).hasFDerivAt.comp z
      (((hh e z hz).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)).fderiv u
  have dr (i) (e : Chart n X) z (hz : z ∈ e.val.target) (u : V(n)) :
      fderiv ℝ (r i ∘ e.val.symm) z u = (fderiv ℂ (Z ∘ e.val.symm) z u i).im :=
    DFunLike.congr_fun ((A i).hasFDerivAt.comp z
      (((hh e z hz).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)).fderiv u
  have hI (i) (e : Chart n X) z (hz : z ∈ e.val.target) :
      hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z := by
    apply chartGradient_im hw (s i) (r i) e hz
    intro v
    rw [dr i e z hz, ds i e z hz, map_smul, Pi.smul_apply, smul_eq_mul, I_mul_im]
  have hdZ (i) (e : Chart n X) z (hz : z ∈ e.val.target) :
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1 := by
    obtain ⟨H,hi,hs⟩ := hiso e z hz
    obtain ⟨v,hv,hD⟩ := hs (Set.mem_univ (Pi.single i 1))
    have he : hw.chartGradient (s i) e z = v := by
      apply chartGradient_eq_of_pairing hw (s i) e hz
      intro u
      rw [hi u v hv, hD, inner_single_re, ds i e z hz]
    exact (congrArg (fderiv ℂ (Z ∘ e.val.symm) z) he).trans hD
  refine ⟨s, r, fun x i ↦ ?_, hI, ?_, ?_, ?_, hdZ⟩
  · change Z x i = ((Z x i).re : ℂ) + I * ((Z x i).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  · intro i j x
    let e := achart V(n) x
    have hz := e.val.map_source (mem_chart_source V(n) x)
    unfold IsPositiveForm.gradientPair
    rw [ds i e _ hz, hdZ j e _ hz]
    by_cases h : i = j <;> simp [h]
  · intro i j x
    let e := achart V(n) x
    have hz := e.val.map_source (mem_chart_source V(n) x)
    unfold IsPositiveForm.gradientPair
    rw [dr i e _ hz, hI j e _ hz, map_smul, hdZ j e _ hz, Pi.smul_apply, smul_eq_mul, I_mul_im]
    by_cases h : i = j <;> simp [h]
  intro i j x
  let e := achart V(n) x
  have hz := e.val.map_source (mem_chart_source V(n) x)
  rw [hw.gradientPair_comm]
  unfold IsPositiveForm.gradientPair
  rw [dr j e _ hz, hdZ i e _ hz]
  by_cases h : j = i <;> simp [h]

end LeanGeometry.Kahler
