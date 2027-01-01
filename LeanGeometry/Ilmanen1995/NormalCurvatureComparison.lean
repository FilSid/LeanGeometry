module

public import LeanGeometry.Ilmanen1995.FrameGraphNormalCurvature
public import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Maximum normal curvature controls the Hilbert–Schmidt norm

The estimate works in arbitrary codimension. We use the induced inner product
to polarize, with no metric identification of the product coordinates.
-/

namespace LeanGeometry.Ilmanen1995
open Function Set
open scoped Matrix
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : P → E} {x : P}

/-- The mixed component on any induced unit vectors is bounded by the
maximum normal curvature, by polarization of the symmetric Hessian. -/
public theorem norm_chartNormalHessian_le_chartMaxNormalCurvature
    (hG : ContDiffAt ℝ 2 G x) (hi : Injective (D G x))
    {u v : P} (hu : ‖D G x u‖ = 1) (hv : ‖D G x v‖ = 1) :
    ‖chartNormalHessian G x frame u v‖ ≤ chartMaxNormalCurvature G x := by
  let H := chartNormalHessian G x frame
  let k := chartMaxNormalCurvature G x
  have hsym := (hG.isSymmSndFDerivAt (by simp)).eq v u
  have he : (4 : ℝ) • H u v = H (u + v) (u + v) - H (u - v) (u - v) := by
    simp only [H, chartNormalHessian, map_add, map_sub, add_apply, sub_apply, hsym]
    module
  have hsum : ‖D G x (u + v)‖ ^ 2 + ‖D G x (u - v)‖ ^ 2 = 4 := by
    rw [map_add, map_sub, parallelogram_law_with_norm ℝ, hu, hv]
    norm_num
  have h : 4 * ‖H u v‖ ≤ k * 4 := by
    calc
      _ = ‖H (u + v) (u + v) - H (u - v) (u - v)‖ := by
        rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ ‖H (u + v) (u + v)‖ + ‖H (u - v) (u - v)‖ := norm_sub_le _ _
      _ ≤ k * ‖D G x (u + v)‖ ^ 2 + k * ‖D G x (u - v)‖ ^ 2 :=
        add_le_add (norm_chartNormalHessian_self_le hi _) (norm_chartNormalHessian_self_le hi _)
      _ = _ := by rw [← mul_add, hsum]
  change ‖H u v‖ ≤ k
  linarith

/-- For a surface in any codimension, the Hilbert–Schmidt norm is at most
twice the maximum normal curvature. The basis in the Gram contraction is
arbitrary. -/
public theorem sqrt_chartSecondFundamentalSq_le_two_mul_chartMaxNormalCurvature
    (hG : ContDiffAt ℝ 2 G x) (hi : Injective (D G x)) (e : Module.Basis (Fin 2) ℝ P) :
    Real.sqrt (chartSecondFundamentalSq G e x) ≤ 2 * chartMaxNormalCurvature G x := by
  have hd : Module.finrank ℝ P = 2 := by simp
  obtain ⟨b, hb⟩ := exists_orthonormal_inducedChartFrame hd hi
  have hspan (a : Module.Basis (Fin 2) ℝ P) :
      Submodule.span ℝ (range fun i ↦ D G x (a i)) = LinearMap.range (D G x).toLinearMap := by
    rw [Set.range_comp' (D G x) a]
    change Submodule.span ℝ ((D G x).toLinearMap '' range a) = _
    rw [← Submodule.map_span, a.span_eq, Submodule.map_top]
  have hframe : frame = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext i
    fin_cases i <;> simp
  have heq (u v : P) : chartNormalHessian G x b u v = chartNormalHessian G x frame u v := by
    simp only [chartNormalHessian, hframe, hspan]
  have hentry (i j : Fin 2) : ‖chartNormalHessian G x b (b i) (b j)‖ ^ 2 ≤
      (chartMaxNormalCurvature G x) ^ 2 := by
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_chartNormalHessian_le_chartMaxNormalCurvature
      hG hi (hb.norm_eq_one i) (hb.norm_eq_one j)) _
  have hk := chartMaxNormalCurvature_nonneg hi
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [chartSecondFundamentalSq_eq_sum_norm_sq_in_basis G e b x hb]
  simp only [Fin.sum_univ_two]
  linarith only [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]

end LeanGeometry.Ilmanen1995
