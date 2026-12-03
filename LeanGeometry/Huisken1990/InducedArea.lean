module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Local induced area and its evolution in the proof of Theorem 3.1 -/

namespace LeanGeometry.Huisken1990

open Matrix
open scoped InnerProductSpace Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jacobi's formula for an invertible real matrix varying in time. -/
public theorem hasDerivAt_metricDet {G : ℝ → Matrix ι ι ℝ} {V : Matrix ι ι ℝ} {t : ℝ}
    (hG : ∀ i j, HasDerivAt (fun s ↦ G s i j) (V i j) t) (hdet : (G t).det ≠ 0) :
    HasDerivAt (fun s ↦ (G s).det) ((G t).det * ((G t)⁻¹ * V).trace) t := by
  let D : (ι → ℝ) [⋀^ι]→L[ℝ] ℝ :=
    { Matrix.detRowAlternating with cont := continuous_id.matrix_det }
  have hm : HasDerivAt (fun s i j ↦ G s i j) V t :=
    hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 (hG i)
  have hd := (D.hasFDerivAt (G t)).comp_hasDerivAt t hm
  have hrow (i : ι) : ∑ j, (V * (G t)⁻¹) i j • G t j = V i := by
    funext k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply] using
      congrFun (congrFun ((G t).nonsing_inv_mul_cancel_right V (isUnit_iff_ne_zero.mpr hdet)) i) k
  have hreplace (i : ι) : D (Function.update (G t) i (V i)) =
      (V * (G t)⁻¹) i i * (G t).det := by
    change ((G t).updateRow i (V i)).det = _
    nth_rw 1 [← hrow i]
    exact Matrix.det_updateRow_sum _ _ _
  convert hd using 1
  · rfl
  calc
    _ = ∑ i, D (Function.update (G t) i (V i)) := by
      simp only [hreplace, ← Finset.sum_mul]
      rw [mul_comm, Matrix.trace_mul_comm]
      rfl
    _ = _ := (D.1.linearDeriv_apply (fun i ↦ G t i) (fun i ↦ V i)).symm

/-- First variation of the local volume density `sqrt(det G)` for positive
determinant. In a coordinate chart for an immersion, `G` is its Gram matrix. -/
public theorem hasDerivAt_metricDensity {G : ℝ → Matrix ι ι ℝ} {V : Matrix ι ι ℝ} {t : ℝ}
    (hG : ∀ i j, HasDerivAt (fun s ↦ G s i j) (V i j) t) (hdet : 0 < (G t).det) :
    HasDerivAt (fun s ↦ Real.sqrt (G s).det)
      (Real.sqrt (G t).det * ((G t)⁻¹ * V).trace / 2) t := by
  convert (hasDerivAt_metricDet hG hdet.ne').sqrt hdet.ne' using 1
  have hroot := Real.sq_sqrt hdet.le
  have hrootpos := Real.sqrt_pos.2 hdet
  field_simp
  rw [hroot]
  ring

section Parametrization

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gram matrix of the spatial differential of a space-time parametrization,
evaluated on a fixed coordinate frame. -/
@[expose] public noncomputable def chartMetric (F : ℝ × X → E) (e : ι → X)
    (z : ℝ × X) : Matrix ι ι ℝ :=
  Matrix.gram ℝ fun i ↦ fderiv ℝ F z (0, e i)

/-- Coefficients of the second fundamental form in Huisken's outward-normal
convention, obtained by differentiating the normal field in coordinates. -/
@[expose] public noncomputable def chartSecondFundamental (F N : ℝ × X → E)
    (e : ι → X) (z : ℝ × X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪fderiv ℝ N z (0, e i), fderiv ℝ F z (0, e j)⟫_ℝ

/-- Commuting the time and spatial derivatives of a chart gives the time
derivative of its tangent vectors under the velocity `kF - Hν`. -/
private theorem hasDerivAt_tangent {F N : ℝ × X → E} {H : ℝ × X → ℝ}
    {t k : ℝ} {x w : X} (hs : ContDiffAt ℝ 2 F (t,x))
    (hN : DifferentiableAt ℝ N (t,x)) (hH : DifferentiableAt ℝ H (t,x))
    (hflow : (fun z ↦ fderiv ℝ F z (1,0)) =ᶠ[𝓝 (t,x)]
      (fun z ↦ k • F z - H z • N z)) :
    HasDerivAt (fun s ↦ fderiv ℝ F (s,x) (0,w))
      (k • fderiv ℝ F (t,x) (0,w) -
        (H (t,x) • fderiv ℝ N (t,x) (0,w) + fderiv ℝ H (t,x) (0,w) • N (t,x))) t := by
  let A := fderiv ℝ (fderiv ℝ F) (t,x)
  have hA := ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have happ (u : ℝ × X) : HasFDerivAt (fun z ↦ fderiv ℝ F z u) (A.flip u) (t,x) := by
    simpa [A] using hA.clm_apply (hasFDerivAt_const u (t,x))
  have hactual := (hs.differentiableAt (by norm_num)).hasFDerivAt.const_smul k
    |>.sub (hH.hasFDerivAt.smul hN.hasFDerivAt)
  have heq := congrArg (fun L : (ℝ × X) →L[ℝ] E ↦ L (0,w))
    ((happ (1,0)).fderiv.symm.trans ((hflow.fderiv_eq (𝕜 := ℝ)).trans hactual.fderiv))
  have hmixed := (hs.isSymmSndFDerivAt (by simp)).eq (1,0) (0,w)
  have hcurve := (happ (0,w)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  convert hcurve using 1
  · rfl
  change _ = A (1,0) (0,w)
  rw [show A (1,0) (0,w) = A (0,w) (1,0) from hmixed]
  exact heq.symm

/-- The induced area density of a local Euclidean parametrization moving at
velocity `k F - H ν` has velocity `(k n - H²) J`, where `n` counts the
coordinate vectors. Taking `k = 0` gives the material area law used on p. 289;
taking `k = 1` gives the area variation of the rescaled equation (4). -/
public theorem hasDerivAt_chartArea_of_flow {F N : ℝ × X → E} {H : ℝ × X → ℝ}
    (e : ι → X) {t k : ℝ} {x : X} (hs : ContDiffAt ℝ 2 F (t,x))
    (hN : DifferentiableAt ℝ N (t,x)) (hH : DifferentiableAt ℝ H (t,x))
    (hflow : (fun z ↦ fderiv ℝ F z (1,0)) =ᶠ[𝓝 (t,x)]
      (fun z ↦ k • F z - H z • N z))
    (horth : ∀ i, ⟪N (t,x), fderiv ℝ F (t,x) (0,e i)⟫_ℝ = 0)
    (himm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F (t,x) (0, e i)))
    (hmean : ((chartMetric F e (t,x))⁻¹ * chartSecondFundamental F N e (t,x)).trace = H (t,x)) :
    HasDerivAt (fun s ↦ Real.sqrt (chartMetric F e (s,x)).det)
      ((k * Fintype.card ι - H (t,x) ^ 2) * Real.sqrt (chartMetric F e (t,x)).det) t := by
  let G := chartMetric F e (t,x)
  have hdet : 0 < G.det := (Matrix.posDef_gram_of_linearIndependent himm).det_pos
  let B := chartSecondFundamental F N e (t,x)
  let V := (2 * k) • G - H (t,x) • (B + Bᵀ)
  have hm (i j) : HasDerivAt (fun s ↦ chartMetric F e (s,x) i j) (V i j) t := by
    have hi := hasDerivAt_tangent (w := e i) hs hN hH hflow
    have hj := hasDerivAt_tangent (w := e j) hs hN hH hflow
    have horth' : ⟪fderiv ℝ F (t,x) (0,e i), N (t,x)⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (horth i)
    convert hi.inner ℝ hj using 1
    · rfl
    simp only [V, G, B, chartMetric, Matrix.gram_apply, chartSecondFundamental, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.of_apply,
      inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_left,
      inner_add_left, real_inner_smul_left, horth, horth',
      real_inner_comm (fderiv ℝ F (t,x) (0,e i)) (fderiv ℝ N (t,x) (0,e j))]
    ring
  have hsym : Gᵀ = G := by
    ext i j
    exact real_inner_comm _ _
  have htranspose : (G⁻¹ * Bᵀ).trace = (G⁻¹ * B).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hsym, Matrix.trace_mul_comm]
  have htr : (G⁻¹ * V).trace = 2 * (k * Fintype.card ι - H (t,x) ^ 2) := by
    simp only [V, mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet.ne'),
      mul_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, htranspose, Matrix.trace_one,
      show (G⁻¹ * B).trace = H (t,x) from hmean, smul_eq_mul]
    ring
  convert hasDerivAt_metricDensity hm hdet using 1
  change _ = Real.sqrt G.det * (G⁻¹ * V).trace / 2
  rw [htr]
  ring

/-- The material area law for equation (1), used in the proof of Theorem 3.1. -/
public theorem hasDerivAt_chartArea_of_mcf {F N : ℝ × X → E} {H : ℝ × X → ℝ}
    (e : ι → X) {t : ℝ} {x : X} (hs : ContDiffAt ℝ 2 F (t,x))
    (hN : DifferentiableAt ℝ N (t,x)) (hH : DifferentiableAt ℝ H (t,x))
    (hflow : (fun z ↦ fderiv ℝ F z (1,0)) =ᶠ[𝓝 (t,x)]
      (fun z ↦ (-H z) • N z))
    (horth : ∀ i, ⟪N (t,x), fderiv ℝ F (t,x) (0,e i)⟫_ℝ = 0)
    (himm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F (t,x) (0, e i)))
    (hmean : ((chartMetric F e (t,x))⁻¹ * chartSecondFundamental F N e (t,x)).trace = H (t,x)) :
    HasDerivAt (fun s ↦ Real.sqrt (chartMetric F e (s,x)).det)
      (-(H (t,x) ^ 2) * Real.sqrt (chartMetric F e (t,x)).det) t := by
  have h := hasDerivAt_chartArea_of_flow e hs hN hH (k := 0) (by
    simpa only [zero_smul, zero_sub, neg_smul] using hflow) horth himm hmean
  simpa only [zero_mul, zero_sub] using h

/-- The induced area variation for the rescaled flow, equation (4). -/
public theorem hasDerivAt_chartArea_of_rescaledMCF {F N : ℝ × X → E} {H : ℝ × X → ℝ}
    (e : ι → X) {t : ℝ} {x : X} (hs : ContDiffAt ℝ 2 F (t,x))
    (hN : DifferentiableAt ℝ N (t,x)) (hH : DifferentiableAt ℝ H (t,x))
    (hflow : (fun z ↦ fderiv ℝ F z (1,0)) =ᶠ[𝓝 (t,x)]
      (fun z ↦ F z - H z • N z))
    (horth : ∀ i, ⟪N (t,x), fderiv ℝ F (t,x) (0,e i)⟫_ℝ = 0)
    (himm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F (t,x) (0, e i)))
    (hmean : ((chartMetric F e (t,x))⁻¹ * chartSecondFundamental F N e (t,x)).trace = H (t,x)) :
    HasDerivAt (fun s ↦ Real.sqrt (chartMetric F e (s,x)).det)
      (((Fintype.card ι : ℝ) - H (t,x) ^ 2) * Real.sqrt (chartMetric F e (t,x)).det) t := by
  have h := hasDerivAt_chartArea_of_flow e hs hN hH (k := 1) (by
    simpa only [one_smul] using hflow) horth himm hmean
  simpa only [one_mul] using h

end Parametrization

end LeanGeometry.Huisken1990
