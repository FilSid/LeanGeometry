module

public import LeanGeometry.Ilmanen1995.MaterialGaussTilt
public import LeanGeometry.Ilmanen1995.MaterialMeanCurvatureNormality
public import LeanGeometry.Ilmanen1995.MaterialVarifoldFirstVariation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Curvature control of a material variation weighted by the squared normal displacement -/

namespace LeanGeometry.Ilmanen1995
open Filter Function Set
open scoped InnerProductSpace Topology
open Huisken1990 (chartGradient chartGradient_spec_basis)
local notation "P" => ℝ × ℝ
local notation "basis" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : P → E} {U : Set P} {z : P}

/-- The squared normal displacement, measured in the tangent plane at the moving point. -/
@[expose] public noncomputable def chartNormalWeight (F : P → E) (p : E) (z : P) : ℝ :=
  ‖F z - p - chartRangeProjection F z (F z - p)‖ ^ 2

/-- The weight stays smooth at its zero set. -/
public theorem contDiffOn_chartNormalWeight (p : E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ 3 F U) (hi : ∀ x ∈ U, Injective (fderiv ℝ F x)) :
    ContDiffOn ℝ 1 (chartNormalWeight F p) U := by
  have ha : ContDiffOn ℝ 1 (fun x ↦ F x - p) U := (hF.of_le (by norm_num)).sub contDiffOn_const
  exact (ha.sub (((contDiffOn_chartRangeProjection hU hF hi).of_le (by norm_num)).clm_apply ha)).norm_sq (𝕜 := ℝ)

/-- Differentiating the moving projector cancels the derivative of the radial vector. -/
public theorem norm_chartGradient_chartNormalWeight_le (p : E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ 3 F U) (hi : ∀ x ∈ U, Injective (fderiv ℝ F x)) (hz : z ∈ U) :
    ‖chartGradient F basis (chartNormalWeight F p) z‖ ≤
      16 * Real.sqrt (chartSecondFundamentalSq F basis z) *
        ‖F z - p - chartRangeProjection F z (F z - p)‖ * ‖F z - p‖ := by
  let f := chartNormalWeight F p
  let g := chartGradient F basis f z
  let A := Real.sqrt (chartSecondFundamentalSq F basis z)
  let a := F z - p
  let n := a - chartRangeProjection F z a
  obtain ⟨⟨u, hu⟩, hPair⟩ := chartGradient_spec_basis basis F f z (hi z hz)
  change fderiv ℝ F z u = g at hu
  have hD := (((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt
    (by norm_num)).hasFDerivAt).sub_const p
  have hP := (((contDiffOn_chartRangeProjection hU hF hi).contDiffAt
    (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hfix : chartRangeProjection F z (fderiv ℝ F z u) = fderiv ℝ F z u :=
    Submodule.starProjection_eq_self_iff.mpr ⟨u, rfl⟩
  have hDer : fderiv ℝ f z u = 2 * ⟪n, -(fderiv ℝ (chartRangeProjection F) z u a)⟫_ℝ := by
    erw [(hD.sub (hP.clm_apply hD)).norm_sq.fderiv]
    simp only [ContinuousLinearMap.comp_apply,
      sub_apply, add_apply, ContinuousLinearMap.flip_apply,
      hfix, sub_add_cancel_left, innerSL_apply_apply, two_smul, two_mul, a, n]
    simp
  have hBound : |fderiv ℝ f z u| ≤ 16 * A * ‖n‖ * ‖a‖ * ‖g‖ := by
    rw [hDer, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [norm_neg]
    have hb := (fderiv ℝ (chartRangeProjection F) z u).le_of_opNorm_le
      (norm_fderiv_chartRangeProjection_apply_le hU hF hi hz u) a
    rw [hu] at hb
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg n))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp only [A]; ring)
  rw [← hPair u, hu, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hBound
  change ‖g‖ ≤ 16 * A * ‖n‖ * ‖a‖
  by_contra! h
  have hg : 0 < ‖g‖ := lt_of_le_of_lt (by positivity) h
  exact (not_lt_of_ge hBound) (by simpa only [sq] using mul_lt_mul_of_pos_right h hg)

omit [FiniteDimensional ℝ E] in
private theorem div_smul (F : P → E) {b : P → ℝ} {Y : P → E}
    (hb : DifferentiableAt ℝ b z) (hY : DifferentiableAt ℝ Y z) :
    chartTangentDivergence F frame (fun x ↦ b x • Y x) z =
      b z * chartTangentDivergence F frame Y z + ⟪chartGradient F frame b z, Y z⟫_ℝ := by
  unfold chartTangentDivergence chartGradient
  erw [(hb.hasFDerivAt.smul hY.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right,
    sum_inner, real_inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]


omit [FiniteDimensional ℝ E] in
private theorem normal_weight_error {r n w K d : ℝ} {H G Y : E}
    (hr : 0 ≤ r) (hn : 0 ≤ n) (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hnr : n ≤ 2*r) (hG : ‖G‖ ≤ 16 * Real.sqrt K * n * r)
    (hH : ‖H‖ ^ 2 ≤ 2*K) (hY : ‖Y‖ ≤ w*r) :
    n^2 * (d - w / 4) - 1156 * (w * r^4) * K ≤
      d*n^2 + ⟪G, Y⟫_ℝ + ⟪H, n^2 • Y⟫_ℝ := by
  have hs := Real.sq_sqrt hK
  have hH' : ‖H‖ ≤ 2 * Real.sqrt K := by
    nlinarith only [hH, hs, hK, Real.sqrt_nonneg K, norm_nonneg H]
  have h₁ : -⟪G, Y⟫_ℝ ≤ 16 * Real.sqrt K * n * r * (w*r) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hG hY (norm_nonneg _) (by positivity)))
  have h₂ : -⟪H, n^2 • Y⟫_ℝ ≤ 2 * Real.sqrt K * (n*(2*r) * (w*r)) := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hH' ?_ (norm_nonneg _) (by positivity)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hnr hn) hY (norm_nonneg _) (by positivity)
  have h₃ := mul_nonneg hw (sq_nonneg (n/2 - 34 * Real.sqrt K * r^2))
  have h₄ := mul_nonneg (by norm_num : (0:ℝ) ≤ 14) (show 0 ≤ w * n * Real.sqrt K * r^2 by positivity)
  linarith only [h₁, h₂, h₃, h₄, congrArg (fun a : ℝ ↦ 1156*w*r^4*a) hs]

/-- The error relative to the ambient divergence is paid for by the
curvature energy, with no lower bound on the normal displacement. -/
public theorem chart_normal_variation_le {Y : E → E} {p : E} {w : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hi : ∀ x ∈ U, Injective (fderiv ℝ F x)) (hz : z ∈ U)
    (hInd : LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (frame i)))
    (hdY : DifferentiableAt ℝ Y (F z)) (hw : 0 ≤ w) (hY : ‖Y (F z)‖ ≤ w * ‖F z - p‖) :
    chartNormalWeight F p z * (surfaceVarifoldDivergence Y
      (F z, chartSurfacePlane F z hInd) - w/4) -
        1156 * (w * ‖F z - p‖^4) * chartSecondFundamentalSq F basis z ≤
      chartTangentDivergence F frame (fun x ↦ chartNormalWeight F p x • Y (F x)) z +
        ⟪chartMeanCurvatureVector F frame z, chartNormalWeight F p z • Y (F z)⟫_ℝ := by
  have hf := (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hb := ((contDiffOn_chartNormalWeight p hU hF hi).contDiffAt
    (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have he : frame = ⇑basis := by funext i; fin_cases i <;> simp
  erw [surfaceVarifoldDivergence_chartSurfacePlane_eq_chart hf hdY hInd,
    div_smul F hb (hdY.comp z hf), he, mul_comm (chartNormalWeight F p z)
      (chartTangentDivergence _ _ _ _)]
  refine normal_weight_error (norm_nonneg _) (norm_nonneg _) hw
    (chartSecondFundamentalSq_nonneg _ _ _ (hi _ hz)) ?_
    (norm_chartGradient_chartNormalWeight_le p hU hF hi hz)
    (chartMeanCurvatureVector_norm_sq_le_two_secondFundamentalSq _ _ _ (hi _ hz)) hY
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add_right (Submodule.norm_starProjection_apply_le _ _) _)

end LeanGeometry.Ilmanen1995
