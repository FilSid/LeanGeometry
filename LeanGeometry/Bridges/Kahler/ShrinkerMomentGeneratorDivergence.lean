module

public import LeanGeometry.Geometry.Kahler.FiberVarianceField
public import LeanGeometry.Geometry.Kahler.VolumeVariation
import LeanGeometry.Geometry.Complex.Cartan
import LeanGeometry.Geometry.Kahler.InverseMetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Weighted divergence of a holomorphic field

For a holomorphic real vector field A, the Lie derivative of ω is a
global closed real (1,1)-form. Its complex trace is the real divergence
of A. Subtracting df(A) gives the divergence for the measure exp(−f) dvol.
This constructs the smooth function in all charts without a Hamiltonian.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
variable {A : Chart n X → (Fin n → ℂ) → (Fin n → ℂ)}

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem contraction_mem (w : ↥(closedForms n X)) (hA : IsSmoothChartField A) :
    (fun e z ↦ (w.val e z).curryLeft (A e z)) ∈ smoothOneForms n X := by
  refine ⟨?_, ?_, ?_⟩
  · intro e z hz
    dsimp only
    rw [w.property.1 e z hz]
    rfl
  · intro e z hz
    have hC : ContDiff ℝ ∞ (fun b : V [⋀^Fin 2]→L[ℝ] ℝ ↦ b.curryLeft) :=
      LinearIsometry.contDiff (𝕜 := ℝ) (E := V [⋀^Fin 2]→L[ℝ] ℝ)
        (F := V →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ) (curryLeftLI (n := 1))
    exact (hC.contDiffAt.comp z (w.property.2.1 e z hz).1).clm_apply (hA.smooth e z hz)
  · intro e q z hz hx v
    have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rw [hv]
    have hm : fderiv ℂ (q.val ∘ e.val.symm) z ∘ ![v 0] =
        ![fderiv ℂ (q.val ∘ e.val.symm) z (v 0)] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [hm]
    have h := w.property.2.2 e q z hz hx (A e z) (v 0)
    rw [hA.change e q z hz hx] at h
    exact h

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem metric_direction_hermitian (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) :
    (fderiv ℝ (metricMatrix w e) z v).IsHermitian := by
  let L : M →L[ℝ] M := (starL ℝ).toContinuousLinearMap
  have he : L ∘ metricMatrix w e =ᶠ[𝓝 z] metricMatrix w e :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ (metricMatrix_isHermitian w e hy).eq
  have hd := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  have h := (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [he.fderiv_eq (𝕜 := ℝ)] at h
  exact congrArg (fun T ↦ T v) h.symm

/-- Cartan's formula for a holomorphic chart field on the entire manifold.
The variation is a closed real form of type (1,1) even for indefinite ω. -/
theorem IsSmoothChartField.exists_lieDerivative_form (hA : IsSmoothChartField A)
    (hhol : ∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (A e) z) (w : ↥(closedForms n X)) :
    ∃ b : ↥(closedForms n X), ∀ e z, z ∈ e.val.target → ∀ v p,
      b.val e z ![v,p] = fderiv ℝ (w.val e) z (A e z) ![v,p] +
        w.val e z ![fderiv ℝ (A e) z v,p] + w.val e z ![v,fderiv ℝ (A e) z p] := by
  let α : ↥(smoothOneForms n X) := ⟨_, contraction_mem w hA⟩
  let b := exteriorDerivative n X α
  have hb (e : Chart n X) z (hz : z ∈ e.val.target) (v p : V) :
      b.val e z ![v,p] = fderiv ℝ (w.val e) z (A e z) ![v,p] +
        w.val e z ![fderiv ℝ (A e) z v,p] + w.val e z ![v,fderiv ℝ (A e) z p] := by
    rw [show b = exteriorDerivative n X α from rfl, exteriorDerivative_apply α e hz]
    exact chart_cartan_identity w α e hz ((hA.smooth e z hz).differentiableAt (by simp))
      (EventuallyEq.refl _ _) v p
  refine ⟨⟨b.val, b.property.1, ?_, b.property.2.2⟩, hb⟩
  intro e z hz
  let J := LinearMap.toMatrix' (fderiv ℂ (A e) z).toLinearMap
  let G := metricMatrix w e z
  have hJ (v : V) : J *ᵥ v = fderiv ℝ (A e) z v := by
    rw [((hhol e z hz).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    exact LinearMap.toMatrix'_mulVec _ _
  refine ⟨(b.property.2.1 e z hz).1, (b.property.2.1 e z hz).2,
    fderiv ℝ (metricMatrix w e) z (A e z) + (Jᴴ * G + G * J),
    (metric_direction_hermitian w e hz _).add ?_, ?_⟩
  · have hG : Gᴴ = G := (metricMatrix_isHermitian w e hz).eq
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hG, add_comm]
  · intro u v
    unfold G
    rw [hb e z hz, fderiv_form_eval w e hz, metricMatrix_eval w e hz, metricMatrix_eval w e hz,
      ← add_assoc, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add,
      dotProduct_add, dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ, Complex.add_im,
      Complex.add_im, mul_add, mul_add]

namespace IsPositiveForm

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem trace_form_apply (hw : IsPositiveForm w) (b : ↥(closedForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    preferredTrace w b.val (e.val.symm z) =
      ((metricMatrix w e z)⁻¹ * metricMatrix b e z).trace.re := by
  let q := achart V (e.val.symm z)
  have hq : e.val.symm z ∈ q.val.source := mem_chart_source _ _
  let J := LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap
  have hJ : IsUnit J.det := by
    have h := (hw.posDef e hz).det_pos.ne'
    rw [metricMatrix_change w e q hz hq, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  have hJ' : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hJ.star
  rw [metricMatrix_change w e q hz hq, metricMatrix_change b e q hz hq]
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left Jᴴ _ hJ', ← Matrix.mul_assoc _ _ J,
    ← Matrix.mul_assoc, trace_mul_cycle, J.mul_nonsing_inv hJ, Matrix.one_mul]
  rfl

/-- The weighted divergence in every chart of a holomorphic field.
The factor of two multiplies the real part of the complex Jacobian trace. -/
theorem exists_drift_divergence (hw : IsPositiveForm w) (f : FunR)
    (hA : IsSmoothChartField A)
    (hhol : ∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (A e) z) :
    ∃ D : FunR, ∀ e : Chart n X, ∀ z ∈ e.val.target,
      D (e.val.symm z) =
        fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (A e z) +
        2 * (LinearMap.toMatrix' (fderiv ℂ (A e) z).toLinearMap).trace.re -
        fderiv ℝ (f ∘ e.val.symm) z (A e z) := by
  obtain ⟨b, hb⟩ := hA.exists_lieDerivative_form hhol w
  let D (x : X) := preferredTrace w b.val x -
    fderiv ℝ (f ∘ (achart V x).val.symm) (chartAt V x x) (A (achart V x) (chartAt V x x))
  have hD (e : Chart n X) z (hz : z ∈ e.val.target) :
      D (e.val.symm z) = ((metricMatrix w e z)⁻¹ * metricMatrix b e z).trace.re -
        fderiv ℝ (f ∘ e.val.symm) z (A e z) := by
    let q := achart V (e.val.symm z)
    have hx : e.val.symm z ∈ q.val.source := mem_chart_source _ _
    let T := q.val ∘ e.val.symm
    have he : f ∘ e.val.symm =ᶠ[𝓝 z] (f ∘ q.val.symm) ∘ T := by
      filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
        (q.val.open_source.eventually_mem hx)] with y hy
      simp only [T, Function.comp_apply, q.val.left_inv hy]
    have ht := ((chart_change_contDiffAt e q hz hx).differentiableAt (by simp)).hasFDerivAt
    have hd := (smooth_in_chart f q (q.val.map_source hx)).differentiableAt (by simp)
    dsimp only [D]
    rw [hw.trace_form_apply b e hz, he.fderiv_eq,
      (hd.hasFDerivAt.comp z (ht.restrictScalars ℝ)).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      hA.change e q z hz hx]
    rfl
  refine ⟨⟨D, ?_⟩, fun e z hz ↦ ?_⟩
  · intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    let e := achart V x
    have hx : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
    have ht : ContDiffAt ℝ ∞
        (fun z ↦ ((metricMatrix w e z)⁻¹ * metricMatrix b e z).trace) (e.val x) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
        (hw.contDiffAt_inverse_metric_entry e hx i j).mul (metricMatrix_entry_smooth b e hx j i)
    have hg := ((smooth_in_chart f e hx).fderiv_right (m := ∞) (by simp)).clm_apply
      (hA.smooth e _ hx)
    apply ((Complex.reCLM.contDiff.contDiffAt.comp (e.val x) ht).sub hg).congr_of_eventuallyEq
    filter_upwards [e.val.open_target.eventually_mem hx] with z hz
    exact hD e z hz
  · rw [hw.log_det_variation e hz ((hhol e z hz).differentiableAt (by simp)) b (hb e z hz)]
    exact hD e z hz

end IsPositiveForm
end LeanGeometry.Kahler
