module

public import LeanGeometry.Geometry.Kahler.ShrinkerDrift
public import LeanGeometry.Geometry.Kahler.DriftBochner
import LeanGeometry.Geometry.Kahler.InverseMetric
import LeanGeometry.Geometry.Kahler.HorizontalFormKernel
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import LeanGeometry.Geometry.Kahler.TraceDivergence
import TauCeti.LinearAlgebra.Matrix.Trace.Square
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Defs
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Drift of the real scalar curvature of a Kähler shrinker

The real trace of the raised Ricci form is twice the Hermitian scalar.
Hamilton's quantity gives a locally constant shift of the potential.
Applying the weighted Bochner formula to the shifted potential gives the
scalar evolution equation in every chart. The estimate uses the real
dimension and permits zero dimension without dividing by the rank.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Metric in
/-- Trace Cauchy–Schwarz for an endomorphism symmetric in a given metric.
Use Qin's metric to apply TauCeti's estimate in an orthonormal basis. -/
theorem sq_trace_le_finrank_mul_trace_mul_self {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (g : LinearMap.BilinForm ℝ F) (hg : g.IsSymm)
    (hp : g.toQuadraticMap.PosDef) (A : Module.End ℝ F)
    (hA : ∀ p q, g (A p) q = g p (A q)) :
    LinearMap.trace ℝ F A ^ 2 ≤
      (Module.finrank ℝ F : ℝ) * LinearMap.trace ℝ F (A * A) := by
  let D := MetricFiberData.ofBilinForm g hg hp
  let : NormedAddCommGroup F :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ F _ _ _ D.toCore
  let : InnerProductSpace ℝ F := @InnerProductSpace.ofCore ℝ F _ _ _ D.toCore.toCore
  let b := stdOrthonormalBasis ℝ F
  have hs : A.IsSymmetric := hA
  have hm := (LinearMap.isHermitian_toMatrix_iff b).mpr hs
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    LinearMap.trace_eq_matrix_trace ℝ b.toBasis, LinearMap.toMatrix_mul]
  simpa only [Fintype.card_fin] using Matrix.sq_trace_le_card_mul_trace_mul_self hm.isSymm

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

namespace IsPositiveForm

/-- The Hermitian trace of the Ricci form is smooth for every positive form. -/
theorem scalar_contMDiff (hw : IsPositiveForm w) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ hw.scalar := by
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e := achart V x
  have hx : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have ht : ContDiffAt ℝ ∞
      (fun z ↦ ((metricMatrix w e z)⁻¹ * metricMatrix hw.ricci e z).trace) (e.val x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      (hw.contDiffAt_inverse_metric_entry e hx i j).mul
        (metricMatrix_entry_smooth hw.ricci e hx j i)
  apply (Complex.reCLM.contDiff.contDiffAt.comp (e.val x) ht).congr_of_eventuallyEq
  filter_upwards [e.val.open_target.eventually_mem hx] with z hz
  exact hw.scalar_apply e hz

/-- The real Riemannian scalar curvature as a smooth function. -/
@[expose] noncomputable def realScalar (hw : IsPositiveForm w) : FunR :=
  ⟨fun x ↦ 2 * hw.scalar x, contMDiff_const.mul hw.scalar_contMDiff⟩

@[simp] theorem realScalar_apply (hw : IsPositiveForm w) (x : X) :
    hw.realScalar x = 2 * hw.scalar x := rfl

/-- Real homogeneity of the drift Laplacian with a fixed weight. -/
theorem driftLaplacian_smul (hw : IsPositiveForm w) (f p : FunR) (c : ℝ) (x : X) :
    hw.driftLaplacian f (c • p) x = c * hw.driftLaplacian f p x := by
  have hg : hw.gradientPair f (c • p) x = c * hw.gradientPair f p x := by
    rw [hw.gradientPair_comm f, hw.gradientPair_comm f]
    let e := achart V x
    have he : (c • p) ∘ e.val.symm = c • (p ∘ e.val.symm) := rfl
    change fderiv ℝ ((c • p) ∘ e.val.symm) (e.val x) (hw.chartGradient f e (e.val x)) = _
    rw [he, fderiv_const_smul_field]
    rfl
  simp only [driftLaplacian, map_smul, metricMatrix_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul, hg]
  ring

/-- The drift Laplacian kills functions constant on each component. -/
theorem driftLaplacian_eq_zero_of_isLocallyConstant (hw : IsPositiveForm w) (f p : FunR)
    (hp : IsLocallyConstant (p : X → ℝ)) (x : X) :
    hw.driftLaplacian f p x = 0 := by
  let e := achart V x
  have he := e.val.map_source (mem_chart_source _ x)
  have hc := ddC_zero_of_locally_constant p hp.eventually_eq
  have hM : metricMatrix (0 : ↥(closedForms n X)) e (e.val x) = 0 := by
    rw [← zero_smul ℝ (0 : ↥(closedForms n X)), metricMatrix_smul, zero_smul]
  have hg : hw.gradientPair f p x = 0 := by
    rw [hw.gradientPair_comm]
    have heq : p ∘ e.val.symm =ᶠ[𝓝 (e.val x)] fun _ ↦ p (e.val.symm (e.val x)) :=
      (e.val.continuousAt_symm he).tendsto.eventually (hp.eventually_eq _)
    change fderiv ℝ (p ∘ e.val.symm) (e.val x) (hw.chartGradient f e (e.val x)) = _
    rw [heq.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  unfold e at hM
  simp only [driftLaplacian, hc, hM, Matrix.trace_zero,
    Complex.zero_re, mul_zero, hg, sub_zero]

/-- A locally constant shift does not change the gradient. -/
theorem chartGradient_sub_of_isLocallyConstant (hw : IsPositiveForm w) (p b : FunR)
    (hb : IsLocallyConstant (b : X → ℝ)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.chartGradient (p - b) e z = hw.chartGradient p e z := by
  have he : (p - b) ∘ e.val.symm =ᶠ[𝓝 z] fun y ↦ (p ∘ e.val.symm) y - b (e.val.symm z) := by
    filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually (hb.eventually_eq _)]
      with y hy
    exact congrArg (p (e.val.symm y) - ·) hy
  have hd : (globalDC n X (p - b)).val e z = (globalDC n X p).val e z := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [globalDC_apply _ e hz, globalDC_apply _ e hz, he.fderiv_eq, fderiv_sub_const]
  rw [chartGradient, hd, chartGradient]

/-- Raise an index of the Ricci form and express the endomorphism in
the real Euclidean model of a holomorphic chart. -/
@[expose] noncomputable def chartRealRicci (hw : IsPositiveForm w) (e : Chart n X) (y : E) :
    Module.End ℝ E :=
  let P := (metricMatrix w e (S y))⁻¹ * metricMatrix hw.ricci e (S y)
  (T).toLinearEquiv.conj (P.mulVecLin.restrictScalars ℝ)

open Matrix in
theorem chartRealRicci_apply (hw : IsPositiveForm w) (e : Chart n X) (y v : E) :
    hw.chartRealRicci e y v =
      T (((metricMatrix w e (S y))⁻¹ * metricMatrix hw.ricci e (S y)) *ᵥ S v) := rfl

/-- Lowering the Ricci endomorphism recovers the real Ricci pairing. -/
theorem chartRealRicci_pairing (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (p q : E) :
    chartRealMetric w e y (hw.chartRealRicci e y p) q = chartRealMetric hw.ricci e y p q :=
  hw.chartRealMetric_raised hw.ricci e hy p q

open Matrix Complex in
/-- The real trace formula holds on every chart of an arbitrary positive form. -/
theorem chartRealRicci_trace (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) :
    LinearMap.trace ℝ E (hw.chartRealRicci e y) = hw.realScalar (e.val.symm (S y)) := by
  let P := (metricMatrix w e (S y))⁻¹ * metricMatrix hw.ricci e (S y)
  let D : V →L[ℝ] V := LinearMap.toContinuousLinearMap (P.mulVecLin.restrictScalars ℝ)
  have hD (v : V) : D v = P *ᵥ v := rfl
  have hdiag (i : Fin n) : (P *ᵥ Pi.single i 1) i = P i i := by
    rw [mulVec_single_one]
    rfl
  rw [show hw.chartRealRicci e y = (T).toLinearEquiv.conj D.toLinearMap from rfl,
    LinearMap.trace_conj', KAWA.realTrace_coordinates, realScalar_apply, hw.scalar_apply e hy]
  change (∑ i, ((D (Pi.single i 1) i).re + (D (I • Pi.single i 1) i).im)) = 2 * P.trace.re
  simp only [hD, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, I_mul_im, hdiag,
    Matrix.trace, Matrix.diag_apply, Complex.re_sum, Finset.mul_sum, two_mul]

private theorem finrank_chartReal (n : ℕ) :
    (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) : ℝ) = 2 * (n : ℝ) := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
    finrank_euclideanSpace, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]

/-- The squared scalar is bounded by the real dimension times the squared
Ricci norm, without a soliton equation or any curvature sign. -/
theorem sq_realScalar_le (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) :
    let P := hw.chartRealRicci e y
    hw.realScalar (e.val.symm (S y)) ^ 2 ≤ 2 * n * LinearMap.trace ℝ E (P * P) := by
  let g : LinearMap.BilinForm ℝ E := (chartRealMetric w e y).toLinearMap₁₂
  have hg : g.IsSymm := ⟨chartRealMetric_symm w e hy⟩
  have hp : g.toQuadraticMap.PosDef := by
    intro v hv
    change 0 < chartRealMetric w e y v v
    rw [chartRealMetric, realMetricPairing_apply]
    exact hw e _ hy (S v) ((S).map_ne_zero_iff.mpr hv)
  have hr (p q : E) :
      g (hw.chartRealRicci e y p) q = g p (hw.chartRealRicci e y q) := by
    change chartRealMetric w e y (hw.chartRealRicci e y p) q =
      chartRealMetric w e y p (hw.chartRealRicci e y q)
    rw [chartRealMetric_symm w e hy p, hw.chartRealRicci_pairing e hy,
      hw.chartRealRicci_pairing e hy, chartRealMetric_symm hw.ricci e hy]
  have ht := sq_trace_le_finrank_mul_trace_mul_self g hg hp (hw.chartRealRicci e y) hr
  rw [hw.chartRealRicci_trace e hy, finrank_chartReal] at ht
  exact ht

/-- The real soliton equation follows pointwise for any scale as soon as
the gradient is complex differentiable at the point in question. -/
theorem chartRealRicci_eq_sub_hessian (hw : IsPositiveForm w) {f : FunR} {a : ℝ}
    (he : hw.ricci + ddC n X f = a • w) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    (ha : DifferentiableAt ℂ (hw.chartGradient f e) (S y)) :
    hw.chartRealRicci e y = a • (1 : Module.End ℝ E) -
      (chartRealCovDeriv w e (hw.chartRealGradient f e) y).toLinearMap := by
  refine LinearMap.ext fun p ↦ (hw.chartRealMetric_invertible e hy).injective ?_
  refine ContinuousLinearMap.ext fun q ↦ ?_
  have hC : fderiv ℝ (f ∘ e.val.symm ∘ S) y (chartRealConnection w e y p q) =
      1 / 2 * chartKoszul w e y p q (T (hw.chartGradient f e (S y))) := by
    rw [← hw.chartRealGradient_pairing f e hy, chartRealMetric_symm w e hy,
      hw.chartRealConnection_lower e hy]
    rfl
  change chartRealMetric w e y (hw.chartRealRicci e y p) q =
    chartRealMetric w e y
      (a • p - chartRealCovDeriv w e (hw.chartRealGradient f e) y p) q
  rw [hw.chartRealRicci_pairing e hy, map_sub, map_smul, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, hw.chartRealCovDeriv_gradient f e hy, hC,
    hw.hessian_sub_koszul f e hy ha, eq_sub_iff_add_eq]
  simp only [chartRealMetric, realMetricPairing_apply]
  exact congrArg (fun b : ↥(closedForms n X) ↦ b.val e (S y) ![S p, Complex.I • S q])
    he

end IsPositiveForm

namespace IsKahlerRicciShrinker

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

private theorem driftLaplacian_realScalar_hessian (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let H := (chartRealCovDeriv w e (hs.positive.chartRealGradient f e) y).toLinearMap
    let x := e.val.symm (S y)
    hs.positive.driftLaplacian f hs.positive.realScalar x =
      2 * a * (2 * a * n - hs.positive.realScalar x) - 2 * LinearMap.trace ℝ E (H * H) := by
  intro H x
  let U : FunR := ⟨hs.positive.gradientSq f, hs.positive.gradientSq_contMDiff f⟩
  let C : FunR := hs.positive.realScalar - ((2 * a) • f - U)
  have hC : IsLocallyConstant (C : X → ℝ) := by
    have he : ⇑C = fun z ↦ hs.positive.gradientSq f z + 2 * hs.positive.scalar z -
        2 * a * f z := by
      funext z
      change 2 * hs.positive.scalar z - (2 * a * f z - hs.positive.gradientSq f z) = _
      ring
    rw [he]
    exact hs.positive.isLocallyConstant_hamilton hs.equation hs.holomorphic
  -- Subtract the componentwise drift intercept divided by the eigenvalue.
  let B : FunR := (2 * a)⁻¹ • (ContMDiffMap.const (2 * a * n) - C)
  have hB : IsLocallyConstant (B : X → ℝ) :=
    hC.comp (fun t ↦ (2 * a)⁻¹ * (2 * a * n - t))
  have hg (z : X) : U z = hs.positive.gradientSq (f - B) z := by
    let r := achart V z
    have hz := r.val.map_source (mem_chart_source _ z)
    change hs.positive.gradientSq f z = _
    rw [IsPositiveForm.gradientSq, IsPositiveForm.gradientSq,
      hs.positive.chartGradient_sub_of_isLocallyConstant f B hB r hz]
  have hu (z : X) : hs.positive.driftLaplacian f (f - B) z = -(2 * a) * (f - B) z := by
    rw [hs.positive.driftLaplacian_sub, hs.positive.driftLaplacian_eq_zero_of_isLocallyConstant
      f B hB, hs.positive.driftLaplacian_self_of_soliton hs.equation]
    change _ = -(2 * a) * (f z - (2 * a)⁻¹ * (2 * a * n -
      (2 * hs.positive.scalar z - (2 * a * f z - hs.positive.gradientSq f z))))
    rw [neg_mul, mul_sub (2 * a), mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero hs.scale_pos.ne')]
    ring
  have he : hs.positive.chartRealGradient (f - B) e =ᶠ[𝓝 y]
      hs.positive.chartRealGradient f e := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact congrArg (euclideanModelEquiv n)
      (hs.positive.chartGradient_sub_of_isLocallyConstant f B hB e hz)
  have hH : chartRealCovDeriv w e (hs.positive.chartRealGradient (f - B) e) y =
      chartRealCovDeriv w e (hs.positive.chartRealGradient f e) y := by
    unfold chartRealCovDeriv
    rw [he.fderiv_eq, he.eq_of_nhds]
  have h := hs.driftLaplacian_gradientSq_eq (f - B) U hg hu e hy
  dsimp only at h
  rw [hH] at h
  have hd := hs.positive.driftLaplacian_eq_zero_of_isLocallyConstant f C hC x
  unfold C at hd
  rw [hs.positive.driftLaplacian_sub, hs.positive.driftLaplacian_sub,
    hs.positive.driftLaplacian_smul, hs.positive.driftLaplacian_self_of_soliton hs.equation] at hd
  change hs.positive.driftLaplacian f U x =
    2 * LinearMap.trace ℝ E (H * H) + 2 * (a - 2 * a) * hs.positive.gradientSq f x at h
  rw [IsPositiveForm.realScalar_apply]
  linarith only [h, hd]

/-- The exact real scalar evolution uses the real trace of the square of
the Ricci endomorphism in the original metric. -/
theorem driftLaplacian_realScalar_eq (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let P := hs.positive.chartRealRicci e y
    let x := e.val.symm (S y)
    hs.positive.driftLaplacian f hs.positive.realScalar x =
      2 * a * hs.positive.realScalar x - 2 * LinearMap.trace ℝ E (P * P) := by
  have hR := hs.positive.chartRealRicci_eq_sub_hessian hs.equation e hy
    ((hs.holomorphic e _ hy).differentiableAt (by simp))
  have ht := hs.positive.chartRealRicci_trace e hy
  rw [hR, map_sub, map_smul, smul_eq_mul,
    LinearMap.trace_one, IsPositiveForm.finrank_chartReal] at ht
  dsimp only
  rw [hs.driftLaplacian_realScalar_hessian e hy, hR]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub,
    map_smul, smul_eq_mul, LinearMap.trace_one, IsPositiveForm.finrank_chartReal]
  linarith only [congrArg (a * ·) ht]

/-- Denominator-free scalar drift inequality in complex dimension `n`.
It applies at critical points and allows arbitrary curvature signs. -/
theorem driftLaplacian_realScalar_le (hs : IsKahlerRicciShrinker w f a) (x : X) :
    (n : ℝ) * hs.positive.driftLaplacian f hs.positive.realScalar x ≤
      2 * n * a * hs.positive.realScalar x - hs.positive.realScalar x ^ 2 := by
  let e := achart V x
  let y := T (e.val x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hy : S y ∈ e.val.target := by
    unfold y
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source hx
  have hxy : e.val.symm (S y) = x := by
    unfold y
    rw [ContinuousLinearEquiv.symm_apply_apply, e.val.left_inv hx]
  have ht := hs.positive.sq_realScalar_le e hy
  dsimp only at ht
  rw [hxy] at ht
  have hd := hs.driftLaplacian_realScalar_eq e hy
  dsimp only at hd
  rw [hxy] at hd
  rw [hd]
  linarith only [ht]

end IsKahlerRicciShrinker
end LeanGeometry.Kahler
