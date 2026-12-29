module

public import LeanGeometry.Geometry.Kahler.DiracBochner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Integration by parts for the weighted holomorphic derivative

A compactly supported flux may be differentiated after multiplication by a
density that is smooth only near the support. The test functions and coefficients
outside that set are immaterial. The conjugated first factor contributes an
antiholomorphic derivative.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter MeasureTheory LeanGeometry.Exterior
open scoped ContDiff Matrix.Norms.Elementwise ComplexConjugate Topology Manifold

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
variable {z : Fin n → ℂ} {u v : (Fin n → ℂ) → (Finset (Fin n) → ℂ)}
    {L : (Fin n → ℂ) → ℝ}

private theorem partial_conj {g : V → ℂ} (hg : DifferentiableAt ℝ g z) (x : V) :
    wirtinger (fun y ↦ star (g y)) z x = star (wirtingerBar g z x) := by
  let C := conjCLE.toContinuousLinearMap
  change wirtinger (C ∘ g) z x = star (wirtingerBar g z x)
  rw [wirtinger, wirtingerBar, (C.hasFDerivAt.comp z hg.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, C,
    smul_eq_mul, Complex.star_def, map_mul, map_add, map_inv₀, map_ofNat, conj_I,
    neg_mul, sub_eq_add_neg]
  rfl

private theorem partial_exp (hL : DifferentiableAt ℝ L z) (x : V) :
    wirtinger (fun y ↦ (Real.exp (L y) : ℂ)) z x =
      (Real.exp (L z) : ℂ) * wirtinger (fun y ↦ (L y : ℂ)) z x := by
  have h : DifferentiableAt ℝ (fun y ↦ (L y : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hL
  simp only [Complex.ofReal_exp, wirtinger, h.hasFDerivAt.cexp.fderiv, _root_.smul_apply,
    smul_eq_mul]
  ring

private theorem partial_mul {g h : V → ℂ} (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) (x : V) :
    wirtinger (fun y ↦ g y * h y) z x = wirtinger g z x * h z + g z * wirtinger h z x := by
  unfold wirtinger
  rw [fderiv_fun_mul hg hh]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Product rule in a weighted pairing with the derivative moved onto its factors. -/
theorem weightedPartial_star_dotProduct (L : V → ℝ) (i : Fin n)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    weightedPartial L i (fun y ↦ star (u y) ⬝ᵥ v y) z =
      star (wirtingerBar u z (Pi.single i 1)) ⬝ᵥ v z + star (u z) ⬝ᵥ weightedPartial L i v z := by
  let p (J : Finset (Fin n)) (y : V) := star (u y J) * v y J
  have hc (J : Finset (Fin n)) : DifferentiableAt ℝ (fun y ↦ star (u y J)) z :=
    conjCLE.toContinuousLinearMap.differentiableAt.comp z (differentiableAt_pi.mp hu J)
  have hp (J : Finset (Fin n)) : DifferentiableAt ℝ (p J) z :=
    (hc J).mul (differentiableAt_pi.mp hv J)
  have hs (x : V) : wirtinger (fun y ↦ star (u y) ⬝ᵥ v y) z x = ∑ J, wirtinger (p J) z x := by
    change wirtinger (fun y ↦ ∑ J, p J y) z x = _
    unfold wirtinger
    rw [fderiv_fun_sum (fun J _ ↦ hp J)]
    simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hb (J : Finset (Fin n)) (x : V) :
      wirtingerBar (fun y ↦ u y J) z x = wirtingerBar u z x J :=
    wirtingerBar_comp_clm (ContinuousLinearMap.proj J : W →L[ℂ] ℂ) hu x
  have hd (J : Finset (Fin n)) (x : V) :
      wirtinger (fun y ↦ v y J) z x = wirtinger v z x J :=
    wirtinger_comp_clm (ContinuousLinearMap.proj J : W →L[ℂ] ℂ) hv x
  rw [weightedPartial, hs, weightedPartial]
  simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, smul_eq_mul]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  unfold p
  rw [partial_mul (hc J) (differentiableAt_pi.mp hv J), partial_conj
    (differentiableAt_pi.mp hu J), hb, hd]
  ring

private theorem smooth_outside {K : Set V} (hK : IsCompact K) {g : V → ℂ}
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (h0 : ∀ x ∉ K, g x = 0) :
    ContDiff ℝ ∞ g := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ K
  · exact hg x hx
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    ((hK.isClosed.isOpen_compl.eventually_mem hx).mono h0)

variable (μ : Measure (Fin n → ℂ)) [μ.IsAddHaarMeasure]

/-- Integrability from smoothness only at a compact support. -/
theorem integrable_of_smooth_on_compact {K : Set V} (hK : IsCompact K) {g : V → ℂ}
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (h0 : ∀ x ∉ K, g x = 0) :
    Integrable g μ :=
  (smooth_outside hK hg h0).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK h0)

private theorem integral_partial_zero {g : V → ℂ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (x : V) : (∫ y, wirtinger g y x ∂μ) = 0 := by
  have hi := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := μ) hg hc
  have hi' : Integrable (fun a ↦ I • fderiv ℝ g a (I • x)) μ := (hi (I • x)).smul I
  unfold wirtinger
  rw [integral_smul, integral_sub (hi _) hi', integral_smul,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hg hc,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hg hc,
    smul_zero, sub_zero, smul_zero]

/-- The integral of a weighted divergence vanishes when the flux has compact support. -/
theorem integral_exp_weightedPartial_eq_zero {K : Set V} (hK : IsCompact K)
    (hL : ∀ x ∈ K, ContDiffAt ℝ ∞ L x) {g : V → ℂ}
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (h0 : ∀ x ∉ K, g x = 0) (i : Fin n) :
    (∫ x, (Real.exp (L x) : ℂ) * weightedPartial L i g x ∂μ) = 0 := by
  let p (x : V) := (Real.exp (L x) : ℂ) * g x
  have hp0 (x : V) (hx : x ∉ K) : p x = 0 := by simp only [p, h0 x hx, mul_zero]
  have hp : ContDiff ℝ ∞ p :=
    smooth_outside hK (fun x hx ↦
      (ofRealCLM.contDiff.contDiffAt.comp x (hL x hx).exp).mul (hg x hx)) hp0
  refine Eq.trans (integral_congr_ae (ae_of_all μ fun x ↦ ?_))
    (integral_partial_zero μ (hp.of_le (by simp)) (HasCompactSupport.intro hK hp0) (Pi.single i 1))
  by_cases hx : x ∈ K
  · have h : DifferentiableAt ℝ (fun y ↦ (Real.exp (L y) : ℂ)) x :=
      ofRealCLM.differentiableAt.comp x ((hL x hx).exp.differentiableAt (by simp))
    unfold p
    dsimp only
    rw [weightedPartial, partial_mul h ((hg x hx).differentiableAt (by simp)),
      partial_exp ((hL x hx).differentiableAt (by simp)), smul_eq_mul]
    ring
  have hz : x ∉ tsupport g :=
    fun h ↦ hx (closure_minimal (Function.support_subset_iff'.mpr h0) hK.isClosed h)
  have hz' : x ∉ tsupport p :=
    fun h ↦ hx (closure_minimal (Function.support_subset_iff'.mpr hp0) hK.isClosed h)
  simp only [weightedPartial, wirtinger, fderiv_of_notMem_tsupport ℝ hz,
    fderiv_of_notMem_tsupport ℝ hz', h0 x hx, _root_.zero_apply,
    smul_zero, sub_zero, add_zero, mul_zero]


/-- Smoothness of the pointwise Hermitian pairing of coordinate vectors. -/
theorem smooth_star_dotProduct (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun y ↦ star (u y) ⬝ᵥ v y) z :=
  ContDiffAt.sum fun J _ ↦
    (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z
      (contDiffAt_pi.mp hu J)).mul (contDiffAt_pi.mp hv J)

/-- The weighted divergence of a vector pairing integrates to zero. The support
condition is on the pairing itself, so either input may be the test function. -/
theorem integral_weighted_pair_eq {K : Set V} (hK : IsCompact K)
    (hL : ∀ x ∈ K, ContDiffAt ℝ ∞ L x)
    (hu : ∀ x ∈ K, ContDiffAt ℝ ∞ u x) {Y : Fin n → V → W}
    (hY : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (Y i) x)
    (h0 : ∀ i, ∀ x ∉ K, star (u x) ⬝ᵥ Y i x = 0)
    {A B : V → ℂ} (hA : ∀ x ∈ K, ContDiffAt ℝ ∞ A x) (hB : ∀ x ∈ K, ContDiffAt ℝ ∞ B x)
    (hA0 : ∀ x ∉ K, A x = 0) (hB0 : ∀ x ∉ K, B x = 0)
    (he : ∀ x ∈ K, A x - B x = (Real.exp (L x) : ℂ) *
      ∑ i, (star (wirtingerBar u x (Pi.single i 1)) ⬝ᵥ Y i x +
        star (u x) ⬝ᵥ weightedPartial L i (Y i) x)) :
    (∫ x, A x ∂μ) = ∫ x, B x ∂μ := by
  let P (i : Fin n) (x : V) := star (u x) ⬝ᵥ Y i x
  let R (i : Fin n) (x : V) := (Real.exp (L x) : ℂ) * weightedPartial L i (P i) x
  have hp (i : Fin n) (x : V) (hx : x ∈ K) : ContDiffAt ℝ ∞ (P i) x :=
    smooth_star_dotProduct (hu _ hx) (hY i _ hx)
  have hr (i : Fin n) (x : V) (hx : x ∈ K) : ContDiffAt ℝ ∞ (R i) x :=
    (ofRealCLM.contDiff.contDiffAt.comp x (hL x hx).exp).mul
      (weightedPartial_smooth (hL x hx) (hp i _ hx) i)
  have hr0 (i : Fin n) (x : V) (hx : x ∉ K) : R i x = 0 := by
    have hz : x ∉ tsupport (P i) :=
      fun h ↦ hx (closure_minimal (Function.support_subset_iff'.mpr (h0 i)) hK.isClosed h)
    simp only [R, weightedPartial, wirtinger, fderiv_of_notMem_tsupport ℝ hz,
      image_eq_zero_of_notMem_tsupport hz, _root_.zero_apply, smul_zero, sub_zero, add_zero,
      mul_zero]
  have heq (x : V) : A x - B x = ∑ i, R i x := by
    by_cases hx : x ∈ K
    · rw [he x hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) ?_
      exact (weightedPartial_star_dotProduct L i ((hu x hx).differentiableAt (by simp))
        ((hY i x hx).differentiableAt (by simp))).symm
    rw [hA0 x hx, hB0 x hx, sub_zero, Finset.sum_eq_zero fun i _ ↦ hr0 i x hx]
  rw [← sub_eq_zero, ← integral_sub (integrable_of_smooth_on_compact μ hK hA hA0)
    (integrable_of_smooth_on_compact μ hK hB hB0)]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_of_smooth_on_compact μ hK (hr i) (hr0 i))]
  exact Finset.sum_eq_zero fun i _ ↦ integral_exp_weightedPartial_eq_zero μ hK hL (hp i) (h0 i) i

end LeanGeometry.Kahler
