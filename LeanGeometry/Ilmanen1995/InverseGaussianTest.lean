module

import all LeanGeometry.Ilmanen1995.GaussianTestCorrection
import LeanGeometry.Ilmanen1995.WeakAreaBlowup
import LeanGeometry.Ilmanen1995.ParabolicShrinkerDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Change from Gaussian tests to signed normalized area tests -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def inverseGaussianTest (f : E → ℝ) (z : E) :=
  f z / backwardGaussian 2 0 z (-1)

private theorem inverseGaussianTest_regular {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : ContDiff ℝ 1 (inverseGaussianTest f) ∧
      HasCompactSupport (inverseGaussianTest f) := by
  have hg : ContDiff ℝ 1 (fun z : E ↦ backwardGaussian 2 0 z (-1)) := by
    unfold backwardGaussian
    exact contDiff_const.mul (((contDiff_id.norm_sq ℝ).neg.div_const _).exp)
  refine ⟨hf.div hg (fun z ↦ (backwardGaussian_pos _ (by norm_num) _).ne'),?_⟩
  exact hc.mono' fun z hz ↦ subset_tsupport f (fun h ↦ hz (by simp [inverseGaussianTest,h]))

omit [InnerProductSpace ℝ E] in
private theorem abs_le_of_compact {Z : Type*} [NormedAddCommGroup Z] {g : E → Z}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖g x‖ ≤ c := by
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max b 0,le_max_right _ _,fun x ↦ ?_⟩
  by_cases hx : g x = 0
  · simp [hx]
  exact (hb x (subset_tsupport g hx)).trans (le_max_left _ _)

private theorem exists_GaussianAdmissible {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c K : ℝ, 0 ≤ c ∧ GaussianAdmissible (inverseGaussianTest f) c K ε := by
  obtain ⟨h,hf'⟩ := inverseGaussianTest_regular hf hc
  obtain ⟨b,hb,h₁⟩ := abs_le_of_compact h.continuous hf'
  obtain ⟨d,_,h₂⟩ := abs_le_of_compact (h.continuous_fderiv one_ne_zero) (hf'.fderiv ℝ)
  let c := 1 + b + d^2/ε
  refine ⟨c,c+b+ε,by unfold c; positivity,h,hf',hε.le,fun x ↦ ?_⟩
  have hle := abs_le.mp (show |inverseGaussianTest f x| ≤ b from h₁ x)
  have hge : d^2/ε ≤ c + inverseGaussianTest f x - 1 := by
    dsimp [c]
    linarith only [hle.1]
  refine ⟨by linarith [div_nonneg (sq_nonneg d) hε.le],by linarith [hle.2],?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (h₂ x) 2).trans
    (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hge)

private theorem inverseGaussianTest_calibration (f : E → ℝ) {T s : ℝ} (hs : s < T) (z : E) :
    let k := Real.sqrt (T-s)
    backwardGaussian 2 T z s * inverseGaussianTest f (k⁻¹ • z) = k⁻¹^2 * f (k⁻¹ • z) := by
  intro k
  have ht := sub_pos.mpr hs
  have hk : 0 < k := Real.sqrt_pos.mpr ht
  have hw := backwardGaussian_two_parabolic_time T hk (-1) (by norm_num) z
  rw [show T+k^2*(-1) = s by dsimp [k]; rw [Real.sq_sqrt ht.le]; ring] at hw
  unfold inverseGaussianTest
  rw [hw]
  have hp := backwardGaussian_pos 2 hs z
  field_simp

variable [MeasurableSpace E] [BorelSpace E]

private theorem GaussianAdmissible.normalized_test
    {M : Type*} [MeasurableSpace M] {X : M → E} (hX : Measurable X)
    {μ : Measure M} {f : E → ℝ} (hf : Continuous f) {c K ε : ℝ}
    (h : GaussianAdmissible (inverseGaussianTest f) c K ε)
    (y : E) {T s : ℝ} (hs : s < T)
    (hfin : (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (X x-y) s) ∂μ) ≠ ⊤) :
    let k := Real.sqrt (T-s)
    let w (x : M) := backwardGaussian 2 T (X x-y) s
    let Z := ∫⁻ x, ENNReal.ofReal (w x) ∂μ
    let A := ∫⁻ x, ENNReal.ofReal (w x * (c + inverseGaussianTest f (k⁻¹ • (X x-y)))) ∂μ
    A ≠ ⊤ ∧ A.toReal = c * Z.toReal +
      ∫ z, f z ∂parabolicAreaRescale y k (μ.map X) := by
  intro k w Z A
  let g (x : M) := inverseGaussianTest f (k⁻¹ • (X x-y))
  have hw : Measurable w := by unfold w backwardGaussian; fun_prop
  have hgm : Measurable g := h.1.continuous.measurable.comp ((hX.sub_const y).const_smul _)
  have hw₀ (x : M) : 0 ≤ w x := (backwardGaussian_pos _ hs _).le
  have hwi : Integrable w μ := ⟨hw.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hw₀)).mpr (lt_top_iff_ne_top.mpr hfin)⟩
  obtain ⟨b,_,hb⟩ := abs_le_of_compact h.1.continuous h.2.1
  have hi : Integrable (fun x ↦ w x * g x) μ := by
    refine (hwi.mul_const b).mono' (hw.mul hgm).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul,Real.norm_of_nonneg (hw₀ x)]
    exact mul_le_mul_of_nonneg_left (hb _) (hw₀ x)
  have hai : Integrable (fun x ↦ w x * (c + g x)) μ := by
    simp_rw [mul_add]
    exact (hwi.mul_const c).add hi
  have ha₀ : 0 ≤ᵐ[μ] (fun x ↦ w x * (c + g x)) :=
    Eventually.of_forall fun x ↦ mul_nonneg (hw₀ x) (zero_le_one.trans (h.2.2.2 _).1)
  have hnn := integral_nonneg_of_ae ha₀
  have he : A = ENNReal.ofReal (∫ x, w x * (c + g x) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hai ha₀).symm
  refine ⟨he.trans_ne ENNReal.ofReal_ne_top,?_⟩
  have hwZ : Z.toReal = ∫ x, w x ∂μ :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hw₀) hw.aestronglyMeasurable).symm
  rw [he,ENNReal.toReal_ofReal hnn,hwZ,integral_parabolicAreaRescale _ _ _ hf]
  erw [integral_map hX.aemeasurable
      (hf.comp (show Continuous (fun z : E ↦ k⁻¹ • (z-y)) by fun_prop)).aestronglyMeasurable]
  simp_rw [mul_add]
  rw [integral_add (hwi.mul_const c) hi,integral_mul_const,mul_comm _ c,← integral_const_mul (k⁻¹^2)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ inverseGaussianTest_calibration f hs (X x-y))

end LeanGeometry.Ilmanen1995
