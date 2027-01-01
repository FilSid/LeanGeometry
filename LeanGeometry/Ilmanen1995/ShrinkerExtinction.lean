module

public import LeanGeometry.Ilmanen1995.ShrinkerBrakkeEquality
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local time integrability through the extinction time of a shrinker

For a squared test the Brakke integrand is bounded above by the square
of the gradient. The integrated equality before extinction then bounds
the negative part as well. Polarization gives the result for arbitrary
compactly supported C¹ spatial tests.
-/

noncomputable section
namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {ν : ℝ → Measure E} {θ : E → ℝ} {P : ℝ → E → SurfacePlane E}

@[expose] public def shrinkerTestRate (ν : ℝ → Measure E) (P : ℝ → E → SurfacePlane E)
    (φ : E → ℝ) (t : ℝ) : ℝ :=
  let H (x : E) := weakShrinkerLiftedMeanCurvature t (x,P t x)
  ∫ x, fderiv ℝ φ x (H x) - φ x * ‖H x‖^2 ∂ν t

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cpt_sq {φ : E → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ φ x ^ 2) := by
  simp_rw [sq]
  exact hc.mul_right

omit [IsFiniteMeasureOnCompacts W] in
private theorem square_upper
    (he : HasRectifiableShrinkerEvolution W ν θ P)
    (hm : ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t < 0, ν t K ≤ C)
    {ψ : E → ℝ} (hd : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t < 0, shrinkerTestRate ν P (fun x ↦ ψ x ^ 2) t ≤ C := by
  obtain ⟨M,hM,hbound⟩ := hm _ hc
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn (hd.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨M.toReal * L^2,by positivity,fun t ht ↦ ?_⟩
  let H (x : E) := weakShrinkerLiftedMeanCurvature t (x,P t x)
  let R (x : E) := fderiv ℝ (fun x ↦ ψ x ^ 2) x (H x) - ψ x ^ 2 * ‖H x‖^2
  let K := tsupport ψ
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hI : Integrable (K.indicator (fun _ : E ↦ L^2)) (ν t) :=
    (integrableOn_const ((hbound t ht).trans_lt hM).ne).integrable_indicator hK
  obtain ⟨_,_,_,_,_,_,_,_,hv⟩ := he.2 t ht
  have hi : Integrable R (ν t) := (hv _ (hd.pow 2) (cpt_sq hc)).1
  have hR (x : E) : R x ≤ K.indicator (fun _ ↦ L^2) x := by
    have hd' : fderiv ℝ (fun z ↦ ψ z ^ 2) x (H x) = 2 * ψ x * fderiv ℝ ψ x (H x) := by
      have h := DFunLike.congr_fun (((hd.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv)
        (H x)
      simpa only [smul_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one, two_nsmul,
        smul_eq_mul, two_mul] using h
    dsimp only [R]
    rw [hd']
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have he' : |fderiv ℝ ψ x (H x)| ≤ L * ‖H x‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ ψ x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hL x hx) (norm_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left he' (abs_nonneg (ψ x))
      rw [← abs_mul] at hmul
      linarith only [le_trans (le_abs_self _) hmul,sq_nonneg (|ψ x| * ‖H x‖-L),
        congrArg (fun a ↦ a * ‖H x‖^2) (sq_abs (ψ x))]
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from hx)]
  refine (integral_mono hi hI hR).trans ?_
  rw [integral_indicator hK,setIntegral_const,smul_eq_mul,measureReal_def]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM.ne (hbound t ht)) (sq_nonneg _)

private theorem square_integrable
    (he : HasRectifiableShrinkerEvolution W ν θ P) (hw : IsWeakStaticSurfaceShrinker W)
    (hm : ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t < 0, ν t K ≤ C)
    {a : ℝ} (ha : a < 0)
    {ψ : E → ℝ} (hd : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    IntegrableOn (shrinkerTestRate ν P (fun x ↦ ψ x ^ 2)) (Ioc a 0) := by
  obtain ⟨C,hC,hb⟩ := square_upper he hm hd hc
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictMono_tendsto' ha
  let R := shrinkerTestRate ν P (fun x ↦ ψ x ^ 2)
  let A (t : ℝ) := ∫ x, ψ x ^ 2 ∂ν t
  have h (i : ℕ) : IntervalIntegrable R volume a (u i) ∧
      A (u i) = A a + ∫ t in a..u i, R t :=
    (he.intervalIntegral_mass hw (hu i).1.le (hu i).2 (hd.pow 2) (cpt_sq hc)).2
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := 2*C*(-a) + A a)
    (fun i ↦ (h i).1.1) ht (.of_forall fun i ↦ ?_)
  have hai := (hu i).1.le
  have hi := (hu i).2
  have hmono := intervalIntegral.integral_mono_on hai (h i).1.norm
    ((intervalIntegrable_const (c := 2*C)).sub (h i).1) (fun t ht ↦ by
      change ‖R t‖ ≤ 2*C - R t
      have hrt : R t ≤ C := hb t (ht.2.trans_lt hi)
      rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (h i).1,
    intervalIntegral.integral_const,smul_eq_mul] at hmono
  rw [← intervalIntegral.integral_of_le hai]
  have hA : 0 ≤ A (u i) := integral_nonneg (fun _ ↦ sq_nonneg _)
  change (∫ t in a..u i, ‖R t‖) ≤ _
  nlinarith [(h i).2]

/-- The signed rate is absolutely integrable up to the extinction time. -/
public theorem HasRectifiableShrinkerEvolution.integrable_to_extinction
    (he : HasRectifiableShrinkerEvolution W ν θ P) (hw : IsWeakStaticSurfaceShrinker W)
    (hm : ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t < 0, ν t K ≤ C)
    {a : ℝ} (ha : a < 0)
    {φ : E → ℝ} (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    IntervalIntegrable (shrinkerTestRate ν P φ) volume a 0 := by
  obtain ⟨r,hr,hrs⟩ := hc.isBounded.subset_ball_lt 0 (0:E)
  let χ : ContDiffBump (0:E) := ⟨r,r+1,hr,by linarith⟩
  let F (x : E) := (φ x + χ x)^2
  let G (x : E) := (φ x - χ x)^2
  have hF : ContDiff ℝ 1 F := (hd.add χ.contDiff).pow 2
  have hG : ContDiff ℝ 1 G := (hd.sub χ.contDiff).pow 2
  have hFc : HasCompactSupport F := cpt_sq (hc.add χ.hasCompactSupport)
  have hGc : HasCompactSupport G := cpt_sq (hc.sub χ.hasCompactSupport)
  have heq (x : E) : (F x - G x) / 4 = φ x := by
    by_cases hx : x ∈ tsupport φ
    · have hh : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall (hrs hx))
      dsimp only [F,G]
      rw [hh]
      ring
    simp [F,G,image_eq_zero_of_notMem_tsupport hx]
  have h1 : IntegrableOn (shrinkerTestRate ν P F) (Ioc a 0) :=
    square_integrable he hw hm ha (hd.add χ.contDiff) (hc.add χ.hasCompactSupport)
  have h2 : IntegrableOn (shrinkerTestRate ν P G) (Ioc a 0) :=
    square_integrable he hw hm ha (hd.sub χ.contDiff) (hc.sub χ.hasCompactSupport)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
  refine (Integrable.div_const (h1.sub h2) 4).congr ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  obtain ⟨_,_,_,_,_,_,_,_,hv⟩ := he.2 t ht.2
  apply ((((hv F hF hFc).2.sub (hv G hG hGc).2).div_const 4).congr_of_eventuallyEq
    (f₁ := fun s ↦ ∫ x, φ x ∂ν s) ?_).unique (hv φ hd hc).2
  filter_upwards [gt_mem_nhds ht.2] with s hs
  let _ := (he.2 s hs).1
  dsimp only [Pi.sub_apply]
  rw [← integral_sub (hF.continuous.integrable_of_hasCompactSupport hFc)
      (hG.continuous.integrable_of_hasCompactSupport hGc), ← integral_div]
  exact integral_congr_ae (.of_forall fun x ↦ (heq x).symm)

/-- The one-sided inequality has zero as a valid right endpoint mass.
There is no assumption on the weak trace at extinction. -/
public theorem HasRectifiableShrinkerEvolution.drop_at_extinction
    (he : HasRectifiableShrinkerEvolution W ν θ P) (hw : IsWeakStaticSurfaceShrinker W)
    (hm : ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t < 0, ν t K ≤ C)
    {a : ℝ} (ha : a < 0)
    {φ : E → ℝ} (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hp : 0 ≤ φ) :
    0 ≤ (∫ x, φ x ∂ν a) + ∫ t in a..0, shrinkerTestRate ν P φ t := by
  have hi := he.integrable_to_extinction hw hm ha hd hc
  have hct := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ha.le] at hct
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictMono_tendsto' ha
  have hlim := (hct 0 (right_mem_Icc.mpr ha.le)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun i ↦ Ioo_subset_Icc_self (hu i)⟩)
  refine ge_of_tendsto (hlim.const_add (∫ x, φ x ∂ν a)) (.of_forall fun i ↦ ?_)
  have h := (he.intervalIntegral_mass hw (hu i).1.le (hu i).2 hd hc).2.2
  exact (integral_nonneg hp).trans_eq h

end LeanGeometry.Ilmanen1995
