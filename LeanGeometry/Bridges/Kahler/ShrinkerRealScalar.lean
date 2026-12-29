module

public import LeanGeometry.Geometry.Kahler.ProductScalar
public import LeanGeometry.Geometry.Kahler.RealMetric
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import LeanGeometry.Bridges.Kahler.ShrinkerRealBilinear
import LeanGeometry.Geometry.Kahler.Hamilton
import LeanGeometry.Geometry.Kahler.TraceDivergence
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisBracket
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
import Mathlib.Tactic.Ring

/-! # Real scalar curvature of a Kähler metric

The real Ricci endomorphism is obtained by raising one index of the
Ricci form with the original Kähler metric. Its real trace is twice
the real part of its complex trace, including in dimension zero.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

-- Adapted from DifferentialGeometry.Geometry.Curvature.ScalarTrace, a module
-- outside the default globs of the pinned DifferentialGeometry package.
private theorem metricScalarAt_eq_trace_ricciSharp (g : SmoothRiemannianMetric J X) (x : X) :
    metricScalarAt g x = LinearMap.trace ℝ (TangentSpace J x) (ricciSharp g x).toLinearMap := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  rw [metricScalar_eq_scal g x, scalarCurv_eq_orthonormal_trace g x b hb,
    LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  change (∑ i, ricciTensor g x (b i) (b i)) = ∑ i, b.repr (ricciSharp g x (b i)) i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : b.repr (ricciSharp g x (b i)) i = g.inner x (ricciSharp g x (b i)) (b i) := by
    rw [basis_repr_eq_sum_inv_inner g x b _ hinv (ricciSharp g x (b i)) i]
    simp [identityInvMetric, diagonalInvMetric]
  exact (inner_ricciSharp g x (b i) (b i)).symm.trans hr.symm

/-- The real scalar curvature of the metric realizing the given positive
Kähler form is twice the scalar defined by its Hermitian trace. -/
theorem IsPositiveForm.metricScalarAt_eq_two_mul_scalar (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    metricScalarAt g x = 2 * hw.scalar x := by
  let e := achart V x
  let z := e.val x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hx
  let A := metricMatrix w e z
  let B := metricMatrix hw.ricci e z
  let H := A⁻¹ * B
  let T : V ≃L[ℝ] TangentSpace J x := euclideanModelEquiv n
  let D : V →L[ℝ] V :=
    T.symm.toContinuousLinearMap.comp ((ricciSharp g x).comp T.toContinuousLinearMap)
  have hST (v : V) : S (T v) = v := (euclideanModelEquiv n).symm_apply_apply v
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  have hAH (v : V) : A *ᵥ (H *ᵥ v) = B *ᵥ v := by
    rw [mulVec_mulVec, show H = A⁻¹ * B from rfl, ← Matrix.mul_assoc, A.mul_nonsing_inv hA,
      Matrix.one_mul]
  have hpair (v : V) (r : TangentSpace J x) :
      g.inner x r (T (H *ᵥ v)) = g.inner x r (ricciSharp g x (T v)) := by
    rw [inner_ricciSharp_right,
      ← ricciFun_eq_ricciTensor_of_basis_identity g x (chartRiemannBasisIdentity_LeviCivita g x),
      hw.ricciFun_eq_realMetricAt hg, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      realMetricAt_symm hw.ricci x (T v) r, hg, realMetricAt_apply, realMetricAt_apply]
    change w.val e z ![S r, I • S (T (H *ᵥ v))] = hw.ricci.val e z ![S r, I • S (T v)]
    rw [hST, hST, metricMatrix_eval w e hz, metricMatrix_eval hw.ricci e hz,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    change 2 * (star (S r) ⬝ᵥ (I • (A *ᵥ (H *ᵥ v)))).im =
      2 * (star (S r) ⬝ᵥ (I • (B *ᵥ v))).im
    rw [hAH]
  have hD (v : V) : D v = H *ᵥ v := by
    let d := T (H *ᵥ v) - ricciSharp g x (T v)
    have hzero : g.inner x d d = 0 := by
      change g.inner x d (T (H *ᵥ v) - ricciSharp g x (T v)) = 0
      rw [map_sub, hpair, sub_self]
    have hd : d = 0 := by
      by_contra hn
      exact (g.pos x d hn).ne' hzero
    have he : T (H *ᵥ v) = ricciSharp g x (T v) := sub_eq_zero.mp hd
    change T.symm (ricciSharp g x (T v)) = H *ᵥ v
    rw [← he, T.symm_apply_apply]
  have htrace : LinearMap.trace ℝ (TangentSpace J x) (ricciSharp g x).toLinearMap =
      LinearMap.trace ℝ V D.toLinearMap :=
    (LinearMap.trace_conj' _ T.symm.toLinearEquiv).symm
  have hdiag (i : Fin n) : (H *ᵥ Pi.single i 1) i = H i i := by
    rw [mulVec_single_one]
    rfl
  have hscalar := hw.scalar_apply e hz
  rw [e.val.left_inv hx] at hscalar
  rw [metricScalarAt_eq_trace_ricciSharp, htrace, KAWA.realTrace_coordinates, hscalar]
  change (∑ i : Fin n, ((D (Pi.single i 1) i).re + (D (I • Pi.single i 1) i).im)) = 2 * H.trace.re
  simp only [hD, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, I_mul_im, hdiag,
    Matrix.trace, Matrix.diag_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end LeanGeometry.Kahler
