module

public import LeanGeometry.Ilmanen1995.ConnectionForm
public import LeanGeometry.Huisken1990.ChartDivergence
import Mathlib.Tactic.Ring

/-! # The induced area in an orthonormal moving frame -/

namespace LeanGeometry.Ilmanen1995

open Filter
open scoped ContDiff InnerProductSpace Topology
open LeanGeometry.Huisken1990 (surfaceDensity)

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The absolute value of the determinant in an induced orthonormal
frame is the actual surface area density in the coordinate frame. -/
public theorem surfaceDensity_eq_abs_det_of_orthonormal {F : X → E} {x : X}
    (b : Module.Basis (Fin 2) ℝ X)
    (hb : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (b i))) (v : Fin 2 → X) :
    surfaceDensity F v x = |b.det v| := by
  let L := fderiv ℝ F x
  let A (i j : Fin 2) := b.repr (v j) i
  have hvec (i : Fin 2) : L (v i) = A 0 i • L (b 0) + A 1 i • L (b 1) := by
    conv_lhs => rw [← b.sum_repr (v i)]
    rw [map_sum, Fin.sum_univ_two]
    simp only [A, map_smul]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hOrth := orthonormal_iff_ite.mp hb
  have hin (i j : Fin 2) : ⟪L (v i), L (v j)⟫_ℝ = A 0 i * A 0 j + A 1 i * A 1 j := by
    rw [hvec i, hvec j]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      L, hOrth, Fin.zero_ne_one, h10, ite_false, ite_true, mul_zero, mul_one,
      zero_add, add_zero]
    ring
  have hdet : b.det v = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    rfl
  rw [surfaceDensity, Matrix.det_fin_two]
  change ∀ i j, ⟪fderiv ℝ F x (v i), fderiv ℝ F x (v j)⟫_ℝ =
    A 0 i * A 0 j + A 1 i * A 1 j at hin
  simp only [Matrix.gram_apply, hin]
  rw [show (A 0 0 * A 0 0 + A 1 0 * A 1 0) * (A 0 1 * A 0 1 + A 1 1 * A 1 1) -
    (A 0 0 * A 0 1 + A 1 0 * A 1 1) * (A 0 1 * A 0 0 + A 1 1 * A 1 0) =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 by ring, Real.sqrt_sq_eq_abs, hdet]

/-- In positive coordinates the structure equation has the same area
density as the induced measure used for material coarea. -/
public theorem extDeriv_chartConnectionForm_eq_neg_curvature_mul_surfaceDensity
    [FiniteDimensional ℝ E] {F : X → E} {x : X} (hF : ContDiffAt ℝ 3 F x)
    (b : Module.Basis (Fin 2) ℝ X) (P : Fin 2 → X → X)
    (hP : ∀ i, ContDiffAt ℝ 2 (P i) x) (hPx : ∀ i, P i x = b i)
    (hframe : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ fderiv ℝ F y (P i y)))
    (v : Fin 2 → X) (hv : 0 ≤ b.det v) :
    extDeriv (chartConnectionForm (fun y ↦ fderiv ℝ F y (P 0 y))
      (fun y ↦ fderiv ℝ F y (P 1 y))) x v =
      -chartCurvatureNumerator (inducedChartMetric F) x b * surfaceDensity F v x := by
  have hb : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (b i)) := by
    simpa only [hPx] using hframe.self_of_nhds
  have hd := extDeriv_chartConnectionForm_eq_neg_curvature_smul_det hF b P hP hPx hframe
  have hvd := congrArg (fun a : X [⋀^Fin 2]→ₗ[ℝ] ℝ ↦ a v) hd
  rw [surfaceDensity_eq_abs_det_of_orthonormal b hb v, abs_of_nonneg hv]
  exact hvd

end LeanGeometry.Ilmanen1995
