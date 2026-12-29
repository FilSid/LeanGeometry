module

public import LeanGeometry.Geometry.Complex.Wirtinger
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-! # Local Rellich compactness from antiholomorphic derivative bounds

For compactly supported complex-valued functions, integration by parts bounds the
real coordinate derivatives by the antiholomorphic ones. The resulting uniform
translation estimate gives total boundedness in `L²` by the
Fréchet–Kolmogorov criterion.
-/

public section

noncomputable section

namespace LeanGeometry

open Complex Filter KAWA MeasureTheory
open scoped ENNReal

private def complexAreaForm : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun a b : ℂ ↦ a.re * b.im - a.im * b.re)
    (fun _ _ _ ↦ by
      simp only [Complex.add_re, Complex.add_im]
      ring)
    (fun _ _ _ ↦ by
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring)
    (fun _ _ _ ↦ by
      simp only [Complex.add_re, Complex.add_im]
      ring)
    (fun _ _ _ ↦ by
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring)

private theorem complexAreaForm_isAlt : complexAreaForm.IsAlt := fun z ↦ by
  simp only [complexAreaForm, LinearMap.mk₂_apply]
  ring

private theorem four_mul_sq_norm_wirtingerBar_value (a b : ℂ) :
    4 * ‖(2 : ℂ)⁻¹ • (a + I • b)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * complexAreaForm a b := by
  have hhalf : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by norm_num [norm_inv]
  rw [norm_smul, hhalf, mul_pow]
  simp only [smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.I_mul_re, Complex.I_mul_im, complexAreaForm, LinearMap.mk₂_apply]
  ring

/-- The squared real derivative norms in a direction and its complex rotation sum to
four times the squared antiholomorphic derivative norm after integration. -/
theorem integral_sq_norm_fderiv_add_rot_eq_four_integral_sq_norm_wirtingerBar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℂ}
    (hf : ContDiff ℝ 2 f) (hsupport : HasCompactSupport f) (v : E) :
    (∫ x, ‖fderiv ℝ f x v‖ ^ 2 ∂μ) + (∫ x, ‖fderiv ℝ f x (I • v)‖ ^ 2 ∂μ) =
      4 * ∫ x, ‖wirtingerBar f x v‖ ^ 2 ∂μ := by
  let A : E → ℂ := fun x ↦ fderiv ℝ f x v
  let B : E → ℂ := fun x ↦ fderiv ℝ f x (I • v)
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hcont := hf₁.continuous_fderiv one_ne_zero
  have hAc : Continuous A := hcont.clm_apply continuous_const
  have hBc : Continuous B := hcont.clm_apply continuous_const
  have hAs : HasCompactSupport A := hsupport.fderiv_apply (𝕜 := ℝ) v
  have hBs : HasCompactSupport B := hsupport.fderiv_apply (𝕜 := ℝ) (I • v)
  have hAi : Integrable (fun x ↦ ‖A x‖ ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport (hAc.norm.pow 2)
      (show HasCompactSupport (fun x ↦ ‖A x‖ ^ 2) from
        hAs.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp))
  have hBi : Integrable (fun x ↦ ‖B x‖ ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport (hBc.norm.pow 2)
      (show HasCompactSupport (fun x ↦ ‖B x‖ ^ 2) from
        hBs.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp))
  have hJi : Integrable (fun x ↦ complexAreaForm (A x) (B x)) μ :=
    Continuous.integrable_of_hasCompactSupport
      ((complexAreaForm.toContinuousBilinearMap.continuous.comp hAc).clm_apply hBc)
      (hAs.mono' <| Function.support_subset_iff'.2 fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hJzero : (∫ x, complexAreaForm (A x) (B x) ∂μ) = 0 :=
    TauCeti.integral_bilinForm_fderiv_apply_eq_zero_of_isAlt complexAreaForm_isAlt hf hsupport v
      (I • v)
  calc
    _ = ∫ x, ‖A x‖ ^ 2 + ‖B x‖ ^ 2 - 2 * complexAreaForm (A x) (B x) ∂μ := by
      have hsub := integral_sub (hAi.add hBi) (hJi.const_mul 2)
      simp only [Pi.add_apply, integral_add hAi hBi, integral_const_mul, hJzero, mul_zero,
        sub_zero] at hsub
      exact hsub.symm
    _ = _ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (four_mul_sq_norm_wirtingerBar_value
        (A x) (B x)).symm)

local notation "V(" n ")" => (Fin n → ℂ)

private theorem norm_clm_le_sum_coordinate_norms {n : ℕ} (L : V(n) →L[ℝ] ℂ) :
    ‖L‖ ≤ ∑ i : Fin n, (‖L (Pi.single i 1)‖ + ‖L (I • Pi.single i 1)‖) := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  have hv : (∑ i : Fin n, (((v i).re • (Pi.single i 1 : V(n)) : V(n)) +
      (v i).im • (I • (Pi.single i 1 : V(n))))) = v := by
    funext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simpa only [Pi.single_eq_same, Complex.real_smul, smul_eq_mul, mul_one] using
        Complex.re_add_im (v j)
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  nth_rw 1 [← hv]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hre : ‖(v i).re‖ ≤ ‖v‖ :=
    (Complex.abs_re_le_norm (v i)).trans (norm_le_pi_norm v i)
  have him : ‖(v i).im‖ ≤ ‖v‖ :=
    (Complex.abs_im_le_norm (v i)).trans (norm_le_pi_norm v i)
  simp only [map_add, map_smul, mul_comm _ ‖v‖, mul_add]
  calc
    _ ≤ ‖(v i).re‖ * ‖L (Pi.single i 1)‖ + ‖(v i).im‖ * ‖L (I • Pi.single i 1)‖ := by
      simpa only [norm_smul] using
        norm_add_le ((v i).re • L (Pi.single i 1)) ((v i).im • L (I • Pi.single i 1))
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hre (norm_nonneg _))
      (mul_le_mul_of_nonneg_right him (norm_nonneg _))

private theorem eLpNorm_fderiv_le_of_wirtingerBar {n : ℕ} {μ : Measure V(n)} [μ.IsAddHaarMeasure]
    {f : V(n) → ℂ} (hf : ContDiff ℝ 2 f) (hsupport : HasCompactSupport f) {D : ℝ}
    (hD : ∀ i : Fin n, (∫ x, ‖wirtingerBar f x (Pi.single i 1)‖ ^ 2 ∂μ) ≤ D) :
    eLpNorm (fderiv ℝ f) 2 μ ≤ ∑ _ : Fin n,
      (ENNReal.ofReal √(4 * D) + ENNReal.ofReal √(4 * D)) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hc := hf₁.continuous_fderiv one_ne_zero
  let a (i : Fin n) (x : V(n)) : ℝ := ‖fderiv ℝ f x (Pi.single i 1)‖
  let b (i : Fin n) (x : V(n)) : ℝ := ‖fderiv ℝ f x (I • Pi.single i 1)‖
  have hbound (v : V(n)) (hv : (∫ x, ‖fderiv ℝ f x v‖ ^ 2 ∂μ) ≤ 4 * D) :
      eLpNorm (fun x ↦ ‖fderiv ℝ f x v‖) 2 μ ≤ ENNReal.ofReal √(4 * D) := by
    have hcv : Continuous (fun x ↦ fderiv ℝ f x v) := hc.clm_apply continuous_const
    have hlp : MemLp (fun x ↦ fderiv ℝ f x v) 2 μ :=
      hcv.memLp_of_hasCompactSupport (hsupport.fderiv_apply (𝕜 := ℝ) v)
    rw [eLpNorm_norm _ hcv.aestronglyMeasurable, hlp.eLpNorm_two_eq_ofReal_sqrt_integral]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hv)
  calc
    eLpNorm (fderiv ℝ f) 2 μ ≤ eLpNorm (∑ i : Fin n, (a i + b i)) 2 μ :=
      eLpNorm_mono_real hc.aestronglyMeasurable fun x ↦ by
        simpa only [Finset.sum_apply, Pi.add_apply, a, b] using
          norm_clm_le_sum_coordinate_norms (fderiv ℝ f x)
    _ ≤ ∑ i : Fin n, eLpNorm (a i + b i) 2 μ := eLpNorm_sum_le (by norm_num)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ ↦ (eLpNorm_add_le (p := 2) (by norm_num)).trans ?_
      have henergy :=
        integral_sq_norm_fderiv_add_rot_eq_four_integral_sq_norm_wirtingerBar
          (μ := μ) hf hsupport (Pi.single i 1)
      have hsum := henergy.le.trans (mul_le_mul_of_nonneg_left (hD i) (by norm_num))
      have hnonneg (v : V(n)) : 0 ≤ ∫ x, ‖fderiv ℝ f x v‖ ^ 2 ∂μ :=
        integral_nonneg fun x ↦ sq_nonneg _
      exact add_le_add
        (hbound _ ((le_add_of_nonneg_right (hnonneg (I • Pi.single i 1))).trans hsum))
        (hbound _ ((le_add_of_nonneg_left (hnonneg (Pi.single i 1))).trans hsum))

/-- A family with fixed compact support and uniform `L²` bounds on the functions
and on each antiholomorphic derivative is totally bounded in `L²`. -/
theorem totallyBounded_range_toLp_of_wirtingerBar {ι : Type*} {n : ℕ} {μ : Measure V(n)}
    [μ.IsAddHaarMeasure] {K : Set V(n)} (hK : IsCompact K) {f : ι → V(n) → ℂ}
    (hf : ∀ j, ContDiff ℝ 2 (f j)) (hsupport : ∀ j, tsupport (f j) ⊆ K) {C D : ℝ}
    (hC : ∀ j, (∫ x, ‖f j x‖ ^ 2 ∂μ) ≤ C)
    (hD : ∀ j (i : Fin n), (∫ x, ‖wirtingerBar (f j) x (Pi.single i 1)‖ ^ 2 ∂μ) ≤ D) :
    ∃ hLp : ∀ j, MemLp (f j) 2 μ,
      TotallyBounded (Set.range fun j ↦ (hLp j).toLp (f j)) := by
  have hcompact (j : ι) : HasCompactSupport (f j) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hsupport j)
  let hLp (j : ι) : MemLp (f j) 2 μ :=
    (hf j).continuous.memLp_of_hasCompactSupport (hcompact j)
  refine ⟨hLp, TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
    (by norm_num) hK.isBounded ?_ (M := ENNReal.ofReal √C) ENNReal.ofReal_ne_top ?_ ?_⟩
  · rintro _ ⟨j, rfl⟩
    filter_upwards [(hLp j).coeFn_toLp] with x hx hxK
    exact hx.trans (image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hsupport j h))
  · rintro _ ⟨j, rfl⟩
    rw [eLpNorm_congr_ae (hLp j).coeFn_toLp, (hLp j).eLpNorm_two_eq_ofReal_sqrt_integral]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hC j))
  · intro ε hε
    let B : ℝ≥0∞ := ∑ _ : Fin n, (ENNReal.ofReal √(4 * D) + ENNReal.ofReal √(4 * D))
    have hB : B ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    obtain ⟨r, hr, hrB⟩ := ENNReal.exists_nnreal_pos_mul_lt hB hε.ne'
    refine ⟨r, NNReal.coe_pos.mpr hr, ?_⟩
    rintro _ ⟨j, rfl⟩ h hh
    have heq : (fun x ↦ (hLp j).toLp (f j) (x + h) - (hLp j).toLp (f j) x) =ᵐ[μ]
        (fun x ↦ f j (x + h) - f j x) :=
      ((measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp
        (hLp j).coeFn_toLp).sub (hLp j).coeFn_toLp
    rw [eLpNorm_congr_ae heq]
    have hf₁ : ContDiff ℝ 1 (f j) := (hf j).of_le (by norm_num)
    have hh' : ‖h‖ₑ ≤ (r : ℝ≥0∞) := by
      exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hh.le)
    have hderiv : eLpNorm (fderiv ℝ (f j)) 2 μ ≤ B :=
      eLpNorm_fderiv_le_of_wirtingerBar (hf j) (hcompact j) (hD j)
    exact (hf₁.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv (by norm_num) h).trans
      ((mul_le_mul' hh' hderiv).trans hrB.le)

end LeanGeometry
