module

public import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
public import LeanGeometry.Ilmanen1995.VectorFirstVariation
import Mathlib.Tactic.Linarith

/-! # The scalar Gauss equation in the material frame

The mean curvature vector in the moving-area theorem uses the coordinate
basis. The Gaussian curvature in Gauss–Bonnet uses an orthonormal frame.
The identities here identify these expressions without a frame convention
on the ambient normal bundle.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped BigOperators ContDiff InnerProductSpace Matrix

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In any material basis the inverse-Gram trace of the normal Hessian
is the sum of its diagonal entries in an induced orthonormal basis. -/
public theorem chartMeanCurvatureVector_eq_sum_orthonormal
    (F : X → E) (e b : Module.Basis (Fin 2) ℝ X) (x : X)
    (hb : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (b i))) :
    chartMeanCurvatureVector F e x = ∑ i, chartNormalHessian F x b (b i) (b i) := by
  let T := fderiv ℝ F x
  let D := fderiv ℝ (fderiv ℝ F) x
  let A := e.toMatrix b
  let A' := b.toMatrix e
  let G := Matrix.gram ℝ (fun i ↦ T (e i))
  have hT (i : Fin 2) : T (b i) = ∑ j, A j i • T (e j) := by
    calc
      _ = T (∑ j, e.repr (b i) j • e j) := congrArg T (e.sum_repr (b i)).symm
      _ = _ := by simp only [A, Module.Basis.toMatrix_apply, map_sum, map_smul]
  have hG : Matrix.gram ℝ (fun i ↦ T (b i)) = Aᵀ * (G * A) := by
    ext i j
    simp only [Matrix.gram_apply, hT, sum_inner, real_inner_smul_left, inner_sum,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, G]
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hG1 : Matrix.gram ℝ (fun i ↦ T (b i)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simpa only [Matrix.gram_apply, Matrix.one_apply] using orthonormal_iff_ite.mp hb i j
  have htrans : A'ᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, show A * A' = 1 from e.toMatrix_mul_toMatrix_flip b,
      Matrix.transpose_one]
  have hProd : G * A = A'ᵀ := calc
    _ = (A'ᵀ * Aᵀ) * (G * A) := by rw [htrans, one_mul]
    _ = A'ᵀ * (Aᵀ * (G * A)) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [← hG, hG1, mul_one]
  have hInv : G⁻¹ = A * Aᵀ := Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc, hProd, htrans])
  have hSpan (d : Module.Basis (Fin 2) ℝ X) :
      Submodule.span ℝ (range (fun i ↦ T (d i))) = LinearMap.range T.toLinearMap := by
    rw [Set.range_comp' T d]
    change Submodule.span ℝ (T.toLinearMap '' range d) = LinearMap.range T.toLinearMap
    rw [← Submodule.map_span, d.span_eq, Submodule.map_top]
  have hD (i : Fin 2) : D (b i) (b i) =
      ∑ j, ∑ k, (A j i * A k i) • D (e j) (e k) := by
    calc
      _ = D (∑ j, A j i • e j) (∑ k, A k i • e k) := by
        simp only [A, Module.Basis.toMatrix_apply, Module.Basis.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  change (Submodule.span ℝ (range (fun i ↦ T (e i))))ᗮ.starProjection
      (∑ j, ∑ k, G⁻¹ j k • D (e j) (e k)) =
    ∑ i, (Submodule.span ℝ (range (fun i ↦ T (b i))))ᗮ.starProjection (D (b i) (b i))
  rw [hSpan e,hSpan b,← map_sum]
  congr 1
  simp only [hInv, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul, hD]
  calc
    _ = ∑ j : Fin 2, ∑ i : Fin 2, ∑ k : Fin 2, (A j i * A k i) • D (e j) (e k) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- This is the Gauss equation for the precise material mean-curvature
vector and squared second fundamental form used in the flow theorem. Its
right side is the curvature in Gauss–Bonnet's induced orthonormal frame. -/
public theorem chart_mean_sq_sub_secondFundamentalSq_eq_twice_intrinsic_curvature
    {F : X → E} {x : X} (hF : ContDiffAt ℝ 3 F x) (e b : Module.Basis (Fin 2) ℝ X)
    (hb : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (b i))) :
    ‖chartMeanCurvatureVector F e x‖ ^ 2 - chartSecondFundamentalSq F e x =
      2 * chartCurvatureNumerator (inducedChartMetric F) x b := by
  rw [chartMeanCurvatureVector_eq_sum_orthonormal F e b x hb,
    chartSecondFundamentalSq_eq_sum_norm_sq_in_basis F e b x hb]
  exact chart_norm_mean_sq_sub_norm_secondFundamental_sq hF b hb

end LeanGeometry.Ilmanen1995
