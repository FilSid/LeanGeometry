module

public import LeanGeometry.Ilmanen1995.NormalizedFlowCoordinates

/-! # Defect energy on compact logarithmic time windows -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared normal residual after normalization. The positive
remaining time multiplies the original squared residual. -/
@[expose] public noncomputable def normalizedFlowDefectSq (δ : ℝ × M → ℝ) (z : ℝ × M) : ℝ :=
  (-normalizedFlowTime z.1) * δ (normalizedFlowTime z.1,z.2)

/-- At one time, the reciprocal defect and area scales cancel in the
true integral. The preimage of the normalized ball is the indicated
smaller unnormalized ball, including all material preimages. -/
public theorem normalizedFlowDefect_lintegral_slice (μ : Kernel ℝ M) [IsSFiniteKernel μ]
    (F : ℝ × M → E) (δ : ℝ × M → ℝ) (u R : ℝ) :
    (∫⁻ x in {x | normalizedFlowPosition F (u,x) ∈ Metric.ball 0 R},
      ENNReal.ofReal (normalizedFlowDefectSq δ (u,x)) ∂(normalizedFlowKernel μ u)) =
    ∫⁻ x in {x | F (normalizedFlowTime u,x) ∈ Metric.ball 0 (Real.sqrt (-normalizedFlowTime u)*R)},
      ENNReal.ofReal (δ (normalizedFlowTime u,x)) ∂(μ (normalizedFlowTime u)) := by
  let s := -normalizedFlowTime u
  let d := Real.sqrt s
  have hs : 0 < s := neg_pos.mpr (normalizedFlowTime_lt_zero u)
  have hd : 0 < d := Real.sqrt_pos.2 hs
  have hBall : {x | normalizedFlowPosition F (u,x) ∈ Metric.ball 0 R} =
      {x | F (normalizedFlowTime u,x) ∈ Metric.ball 0 (d*R)} := by
    ext x
    change normalizedFlowFactor u • F (normalizedFlowTime u,x) ∈ Metric.ball 0 R ↔ _
    rw [normalizedFlowFactor_eq_sqrt_inv u]
    simp only [mem_ofPred_eq,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs]
    change |d⁻¹| * ‖F (normalizedFlowTime u,x)‖ < R ↔ ‖F (normalizedFlowTime u,x)‖ < d * R
    rw [abs_of_pos (inv_pos.mpr hd),inv_mul_lt_iff₀ hd]
  rw [hBall,normalizedFlowKernel_apply,normalizedFlowFactor_sq,Measure.restrict_smul,
    lintegral_smul_measure,smul_eq_mul]
  simp_rw [normalizedFlowDefectSq,← show s = -normalizedFlowTime u from rfl,ENNReal.ofReal_mul hs.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),inv_mul_cancel₀ hs.ne',ENNReal.ofReal_one,one_mul]

/-- On a compact normalized time window the residual energy is controlled by
a fixed physical ball and the reciprocal distance of the right endpoint
from zero. The time change has the remaining factor \(1/(-t)\). -/
public theorem normalizedFlowDefect_lintegral_le_physical (μ : Kernel ℝ M) [IsSFiniteKernel μ]
    (F : ℝ × M → E) (δ : ℝ × M → ℝ) (u v : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ τ in Ioc u v, ∫⁻ x in {x | normalizedFlowPosition F (τ,x) ∈ Metric.ball 0 R},
      ENNReal.ofReal (normalizedFlowDefectSq δ (τ,x)) ∂(normalizedFlowKernel μ τ)) ≤
    ENNReal.ofReal ((-normalizedFlowTime v)⁻¹) *
      ∫⁻ t in Ioc (normalizedFlowTime u) (normalizedFlowTime v),
        ∫⁻ x in {x | F (t,x) ∈ Metric.ball 0 (Real.sqrt (-normalizedFlowTime u)*R)},
          ENNReal.ofReal (δ (t,x)) ∂(μ t) := by
  simp_rw [normalizedFlowDefect_lintegral_slice]
  rw [lintegral_normalizedFlowTime,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioc
  intro t ht
  have ht₀ := ht.2.trans_lt (normalizedFlowTime_lt_zero v)
  rw [normalizedFlowTime_clock ht₀]
  have hM : (-t)⁻¹ ≤ (-normalizedFlowTime v)⁻¹ :=
    inv_anti₀ (neg_pos.mpr (normalizedFlowTime_lt_zero v)) (neg_le_neg ht.2)
  have hSub : {x | F (t,x) ∈ Metric.ball 0 (Real.sqrt (-t)*R)} ⊆
      {x | F (t,x) ∈ Metric.ball 0 (Real.sqrt (-normalizedFlowTime u)*R)} :=
    preimage_mono (Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (neg_le_neg ht.1.le)) hR))
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hM)
    (lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl)

end LeanGeometry.Ilmanen1995
