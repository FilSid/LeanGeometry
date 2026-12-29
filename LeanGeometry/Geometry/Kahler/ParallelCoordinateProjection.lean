module

public import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
import LeanGeometry.Geometry.Kahler.HorizontalCoordinateRate
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Parallel projections from real and imaginary coordinate gradients

In the proof of Xu–Zhang Theorem 1.2 the gradients of the real and
imaginary parts of flat coordinates form a parallel orthonormal frame.
Differentiate the sum of their rank-one operators by metric compatibility.
The local argument also applies to a finite family of parallel fields
without an orthonormality condition. Commuting two derivatives shows
that curvature annihilates the image.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Filter
open scoped Topology Manifold ContDiff ComplexOrder

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V(" j ")" => (Fin j → ℂ)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- A field parallel in a neighborhood lies in the kernel of the curvature. -/
theorem IsPositiveForm.chartRealCurvature_eq_zero_of_parallel (hw : IsPositiveForm w)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) {W : E → E}
    (hW : ContDiffAt ℝ 2 W y)
    (hpar : ∀ᶠ x in 𝓝 y, ∀ p, chartRealCovDeriv w e W x p = 0)
    (u v : E) : chartRealCurvature w e y u v (W y) = 0 := by
  let A := chartRealConnection w e
  have hdA := ((hw.chartRealConnection_smooth e hy).differentiableAt (by simp)).hasFDerivAt
  have hdW := (hW.differentiableAt two_ne_zero).hasFDerivAt
  have hd := (hW.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have he (q : E) : (fun x ↦ fderiv ℝ W x q) =ᶠ[𝓝 y] fun x ↦ -A x q (W x) := by
    filter_upwards [hpar, (S).continuous.continuousAt.eventually
      (e.val.open_target.eventually_mem hy)] with x hx hx'
    rw [show A x q (W x) = _ from chartRealConnection_symm w e hx' q (W x)]
    exact eq_neg_of_add_eq_zero_left (hx q)
  have h (p q : E) :
      fderiv ℝ (fderiv ℝ W) y p q = A y q (A y p (W y)) - fderiv ℝ A y p q (W y) := by
    have hl := (ContinuousLinearMap.apply ℝ E q).hasFDerivAt.comp y hd
    have hr := ((hdA.clm_apply (hasFDerivAt_const q y)).clm_apply hdW).neg
    have hh := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq (he q))) p
    change fderiv ℝ (fderiv ℝ W) y p q = -(A y q (fderiv ℝ W y p) +
      (A y (0 : E) + fderiv ℝ A y p q) (W y)) at hh
    rw [hh, (he p).eq_of_nhds, map_neg, map_zero, zero_add]
    abel
  have hs := (hW.isSymmSndFDerivAt (by norm_num)).eq u v
  rw [h, h] at hs
  rw [chartRealCurvature_apply]
  dsimp only [A] at hs
  rw [sub_eq_zero, add_comm, add_comm (fderiv ℝ (chartRealConnection w e) y v u (W y))]
  exact (sub_eq_sub_iff_add_eq_add.mp hs).symm

private theorem deriv_rank_one (hw : IsPositiveForm w)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) {W : E → E}
    (hW : DifferentiableAt ℝ W y) (u v : E) (hpar : chartRealCovDeriv w e W y u = 0) :
    let g := chartRealMetric w e
    let A := chartRealConnection w e y
    let F := fun x ↦ g x (W x) v • W x
    DifferentiableAt ℝ F y ∧
      fderiv ℝ F y u + A u (F y) = g y (W y) (A u v) • W y := by
  intro g A F
  have hg : DifferentiableAt ℝ g y := (chartRealMetric_smooth w e hy).differentiableAt (by simp)
  have h := (hg.clm_apply hW).clm_apply (differentiableAt_const v)
  have hd : fderiv ℝ W y u = -A u (W y) := by
    rw [chartRealCovDeriv_apply, chartRealConnection_symm w e hy] at hpar
    exact eq_neg_of_add_eq_zero_left hpar
  have hc : fderiv ℝ (fun x ↦ g x (W x) v) y u = g y (W y) (A u v) := by
    rw [fderiv_clm_apply (hg.clm_apply hW) (differentiableAt_const v), fderiv_clm_apply hg hW]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fderiv_const_apply, _root_.zero_apply, map_zero, zero_add, hd, map_neg, _root_.neg_apply,
      g, A, hw.chartRealConnection_metric e hy]
    abel
  refine ⟨h.smul hW, ?_⟩
  unfold F
  rw [fderiv_fun_smul h hW, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, hc, hd, smul_neg, map_smul]
  abel

/-- A local sum of metric rank-one operators built from parallel vector
fields is parallel, and curvature vanishes on its image. The family need
not be orthonormal or even independent. -/
theorem IsPositiveForm.parallel_of_frame (hw : IsPositiveForm w)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {ι : Type*} [Fintype ι] (W : ι → E → E) (P : E → E → E)
    (hW : ∀ i, ContDiffAt ℝ 2 (W i) y)
    (hpar : ∀ i, ∀ᶠ x in 𝓝 y, ∀ v, chartRealCovDeriv w e (W i) x v = 0)
    (hP : ∀ᶠ x in 𝓝 y, ∀ p, P x p = ∑ i, chartRealMetric w e x (W i x) p • W i x)
    (u v b : E) :
    chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
      chartRealCurvature w e y u v (P y b) = 0 := by
  constructor
  · let F := fun i x ↦ chartRealMetric w e x (W i x) v • W i x
    have hF (i : ι) := deriv_rank_one hw e hy ((hW i).differentiableAt two_ne_zero)
      u v ((hpar i).self_of_nhds u)
    have h : (fun x ↦ P x v) =ᶠ[𝓝 y] fun x ↦ ∑ i, F i x := hP.mono fun _ hx ↦ hx v
    rw [chartRealCovDeriv_apply, chartRealConnection_symm w e hy, h.fderiv_eq, h.eq_of_nhds,
      fderiv_fun_sum (A := F) (fun i _ ↦ (hF i).1), _root_.sum_apply,
      map_sum, ← Finset.sum_add_distrib, hP.self_of_nhds]
    exact Finset.sum_congr rfl fun i _ ↦ (hF i).2
  rw [hP.self_of_nhds, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, hw.chartRealCurvature_eq_zero_of_parallel e hy (hW i) (hpar i), smul_zero]

variable [IsManifold 𝓘(ℂ, V(n)) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

private theorem pairing_coordinate (hw : IsPositiveForm w)
    (Z : X → V(d)) (i : Fin d) (L : ℂ →L[ℝ] ℝ)
    (s : FunR) (hs : ∀ x, s x = L (Z x i)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (hd : DifferentiableAt ℂ (Z ∘ e.val.symm) (S y))
    (v : E) :
    chartRealMetric w e y (hw.chartRealGradient s e y) v =
      L (fderiv ℂ (Z ∘ e.val.symm) (S y) (S v) i) := by
  let R : V(d) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.proj i)
  have he : s ∘ e.val.symm ∘ S = R ∘ (Z ∘ e.val.symm) ∘ S := funext fun _ ↦ hs _
  rw [hw.chartRealGradient_pairing s e hy, he,
    (R.hasFDerivAt.comp y ((hd.hasFDerivAt.restrictScalars ℝ).comp y (S).hasFDerivAt)).fderiv]
  rfl

/-- The endomorphism of the Levi form of half the squared norm is the
sum of the metric rank-one operators for the real and imaginary gradients.
This also holds at critical points of the holomorphic map. -/
theorem IsPositiveForm.raised_eq_sum_of_coordinates (hw : IsPositiveForm w)
    (p : FunR) (s r : Fin d → FunR) (Z : X → V(d))
    (hnorm : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (v : E) :
    let W := fun i ↦ hw.chartRealGradient (Sum.elim s r i) e y
    T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v) =
      ∑ i, chartRealMetric w e y (W i) v • W i := by
  intro W
  let D := fderiv ℂ (Z ∘ e.val.symm) (S y)
  let J := LinearMap.toMatrix' D.toLinearMap
  let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
  have hAP : metricMatrix w e (S y) * P = (1 / 2 : ℝ) • (Jᴴ * J) := by
    rw [show P = _ from rfl, Matrix.mul_nonsing_inv_cancel_left _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hw.posDef e hy).isUnit)]
    exact metricMatrix_ddC_half_sum_norm_sq Z hhol p hnorm e hy
  have hJ (a : V(n)) : J *ᵥ a = D a := LinearMap.toMatrix'_mulVec D.toLinearMap a
  have hpair (u : E) : chartRealMetric w e y (T (P *ᵥ S v)) u =
      (star (D (S u)) ⬝ᵥ D (S v)).re := by
    rw [chartRealMetric_symm w e hy, chartRealMetric, realMetricPairing_apply,
      ContinuousLinearEquiv.symm_apply_apply, metricMatrix_eval w e hy, mulVec_smul,
      dotProduct_smul, smul_eq_mul, I_mul_im, mulVec_mulVec, hAP, smul_mulVec,
      dotProduct_smul, Complex.smul_re, smul_eq_mul, ← mulVec_mulVec,
      dotProduct_mulVec (star (S u)) Jᴴ, ← star_mulVec, hJ, hJ]
    ring
  have hd := (hhol e _ hy).differentiableAt (by simp)
  have hs (i : Fin d) (u : E) :
      chartRealMetric w e y (W (.inl i)) u = (D (S u) i).re :=
    pairing_coordinate hw Z i reCLM (s i) (fun x ↦ by simp [hZ]) e hy hd u
  have hr (i : Fin d) (u : E) :
      chartRealMetric w e y (W (.inr i)) u = (D (S u) i).im :=
    pairing_coordinate hw Z i imCLM (r i) (fun x ↦ by simp [hZ]) e hy hd u
  apply (hw.chartRealMetric_invertible e hy).injective
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change chartRealMetric w e y (T (P *ᵥ S v)) u = _
  rw [hpair, map_sum, _root_.sum_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, _root_.smul_apply, _root_.smul_apply, hs, hs, hr, hr, Pi.star_apply,
    Complex.star_def, mul_re, conj_re, conj_im, smul_eq_mul, smul_eq_mul]
  ring

/-- The raised Levi form from holomorphic coordinates with parallel real
and imaginary gradients is parallel and has curvature-free image. For a
Riemannian submersion it is the horizontal orthogonal projection. -/
theorem IsPositiveForm.parallel_projection_of_coordinates (hw : IsPositiveForm w)
    (p : FunR) (s r : Fin d → FunR) (Z : X → V(d))
    (hnorm : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hpar : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y v = 0)
    (hrot : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y v = 0)
    (e : Chart n X) (y : E) (hy : S y ∈ e.val.target) (u v b : E) :
    let P := fun x (t : E) ↦
      T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S t)
    chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
      chartRealCurvature w e y u v (P y b) = 0 := by
  intro P
  let W := fun i ↦ hw.chartRealGradient (Sum.elim s r i) e
  have ht := (S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)
  refine hw.parallel_of_frame e hy W P (fun i ↦ ?_) (fun i ↦ ?_) ?_ u v b
  · exact (hw.chartRealGradient_smooth (Sum.elim s r i) e hy).of_le (by simp)
  · filter_upwards [ht] with x hx
    cases i with
    | inl i => exact hpar i e x hx
    | inr i => exact hrot i e x hx
  filter_upwards [ht] with x hx
  exact hw.raised_eq_sum_of_coordinates p s r Z hnorm hZ hhol e hx

end LeanGeometry.Kahler
