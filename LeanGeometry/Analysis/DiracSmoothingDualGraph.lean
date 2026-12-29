module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import LeanGeometry.Analysis.DiracSmoothing

/-!
# Graph approximation for the distributional transpose of a first-order operator

We use the complex bilinear pairing. Thus the transpose has no conjugations, and
its zeroth-order coefficient contains the negative derivatives of the principal
coefficients. Expand the distributional pairing on real tests before applying
local graph approximation.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace DiracSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I J D : Type*} [Fintype D] {K U : Set E}

/-- A first-order operator in fixed real directions, acting on complex components. -/
@[expose] def firstOrder [Fintype J] (e : D → E) (A : I → J → D → E → ℂ)
    (B : I → J → E → ℂ) (v : J → E → ℂ) (i : I) (x : E) : ℂ :=
  ∑ j, ((∑ d, A i j d x * fderiv ℝ (v j) x (e d)) + B i j x * v j x)

/-- The formal transpose with respect to the bilinear pairing against Haar measure. -/
@[expose] def firstOrderTranspose [Fintype I] (e : D → E) (A : I → J → D → E → ℂ)
    (B : I → J → E → ℂ) (u : I → E → ℂ) (j : J) (x : E) : ℂ :=
  ∑ i, ((∑ d, -A i j d x * fderiv ℝ (u i) x (e d)) +
    (B i j x - ∑ d, fderiv ℝ (A i j d) x (e d)) * u i x)

private theorem test_identity {A : D → E → ℂ} {φ : E → ℝ} {y : E}
    (hA : ∀ d, DifferentiableAt ℝ (A d) y) (hφ : DifferentiableAt ℝ φ y)
    (e : D → E) (u B : ℂ) :
    u * ((∑ d, A d y * fderiv ℝ (Complex.ofRealCLM ∘ φ) y (e d)) +
      B * Complex.ofRealCLM (φ y)) =
    (∑ d, -(fderiv ℝ (fun t ↦ φ t • -A d t) y (e d)) * u) +
      φ y • ((B - ∑ d, fderiv ℝ (A d) y (e d)) * u) := by
  have hterm (d : D) :
      -(fderiv ℝ (fun t ↦ φ t • -A d t) y (e d)) * u =
        (A d y * fderiv ℝ (Complex.ofRealCLM ∘ φ) y (e d) +
          fderiv ℝ (A d) y (e d) * Complex.ofRealCLM (φ y)) * u := by
    rw [fderiv_fun_smul (f := fun t ↦ -A d t) hφ (hA d).neg, fderiv_fun_neg,
      (Complex.ofRealCLM.hasFDerivAt.comp y hφ.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Complex.real_smul, Complex.ofRealCLM_apply]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    Complex.real_smul, Complex.ofRealCLM_apply]
  ring

private theorem continuousOn_correction (hU : IsOpen U) (e : D → E)
    {A : D → E → ℂ} {B : E → ℂ} (hA : ∀ d, ContDiffOn ℝ 1 (A d) U)
    (hB : ContinuousOn B U) :
    ContinuousOn (fun x ↦ B x - ∑ d, fderiv ℝ (A d) x (e d)) U :=
  hB.sub (continuousOn_finsetSum _ fun d _ ↦
    ((hA d).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem integral_test_identity (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (e : D → E) {A : D → E → ℂ} {B u : E → ℂ}
    (hA : ∀ d, ContDiffOn ℝ 1 (A d) U) (hB : ContinuousOn B U)
    (hu : MemLp u 2 μ) (huK : Function.support u ⊆ K) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ y, u y * ((∑ d, A d y * fderiv ℝ (Complex.ofRealCLM ∘ φ) y (e d)) +
      B y * Complex.ofRealCLM (φ y)) ∂μ =
    (∑ d, ∫ y, -(fderiv ℝ (fun t ↦ φ t • -A d t) y (e d)) * u y ∂μ) +
      ∫ y, φ y • ((B y - ∑ d, fderiv ℝ (A d) y (e d)) * u y) ∂μ := by
  have hi {f : E → ℂ} (hf : ContinuousOn f U) : Integrable (fun y ↦ f y * u y) μ := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right f u).trans huK)).mp
    exact ((hf.mono hKU).memLp_restrict_of_subset_isCompact
      hK hK.measurableSet Subset.rfl 2).integrable_mul (hu.restrict K)
  have hiA (d : D) : Integrable
      (fun y ↦ -(fderiv ℝ (fun t ↦ φ t • -A d t) y (e d)) * u y) μ := by
    have hd : ContDiffOn ℝ 1 (fun t ↦ φ t • -A d t) U :=
      (hφ.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.smul (hA d).neg
    exact hi ((hd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).neg
  have hiB : Integrable
      (fun y ↦ φ y • ((B y - ∑ d, fderiv ℝ (A d) y (e d)) * u y)) μ := by
    simp_rw [← smul_mul_assoc]
    exact hi (hφ.continuous.continuousOn.smul (continuousOn_correction hU e hA hB))
  rw [← integral_finsetSum _ (fun d _ ↦ hiA d), ← integral_add
    (integrable_finsetSum _ (fun d _ ↦ hiA d)) hiB]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ K
  · exact test_identity (fun d ↦ (hA d).differentiableOn_one.differentiableAt
      (hU.mem_nhds (hKU hy))) (hφ.differentiable (by simp) y) e (u y) (B y)
  · have h0 := Function.notMem_support.mp (mt (@huK y) hy)
    simp only [h0, zero_mul, mul_zero, smul_zero, Finset.sum_const_zero, add_zero]

variable [FiniteDimensional ℝ E] [Fintype I]

/-- Approximate a compactly supported weak solution of the transposed system
by smooth inputs with convergence of both the inputs and the classical transposes. -/
theorem exists_smooth_transpose_graph_approximation
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (e : D → E) {A : I → J → D → E → ℂ} {B : I → J → E → ℂ}
    (hA : ∀ i j d, ContDiffOn ℝ 1 (A i j d) U) (hB : ∀ i j, ContinuousOn (B i j) U)
    {u : I → E → ℂ} {g : J → E → ℂ} (hu : ∀ i, MemLp (u i) 2 μ)
    (hg : ∀ j, MemLp (g j) 2 μ) (huK : ∀ i, Function.support (u i) ⊆ K)
    (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hw : ∀ j (φ : E → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, φ y * g j y ∂μ = ∑ i, ∫ y, u i y *
        ((∑ d, A i j d y * fderiv ℝ φ y (e d)) + B i j y * φ y) ∂μ) :
    ∃ (L : Set E) (w : ℕ → I → E → ℂ), IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
      (∀ n i, ContDiff ℝ ∞ (w n i) ∧ HasCompactSupport (w n i) ∧ tsupport (w n i) ⊆ L) ∧
      (∀ i, Tendsto (fun n ↦ eLpNorm (w n i - u i) 2 μ) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun n ↦ eLpNorm (firstOrderTranspose e A B (w n) j - g j) 2 μ)
        atTop (𝓝 0) := by
  let A' := fun j i d x ↦ -A i j d x
  let B' := fun j i x ↦ B i j x - ∑ d, fderiv ℝ (A i j d) x (e d)
  have hA' (j : J) (i : I) (d : D) : ContDiffOn ℝ 1 (A' j i d) U := (hA i j d).neg
  have hB' (j : J) (i : I) : ContinuousOn (B' j i) U :=
    continuousOn_correction hU e (hA i j) (hB i j)
  have hw' (j : J) (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφU : tsupport φ ⊆ U) :
      ∫ y, φ y • g j y ∂μ = ∑ i, ((∑ d,
        ∫ y, -(fderiv ℝ (fun t ↦ φ t • A' j i d t) y (e d)) * u i y ∂μ) +
        ∫ y, φ y • (B' j i y * u i y) ∂μ) := by
    have hc := hw j (Complex.ofRealCLM ∘ φ) (Complex.ofRealCLM.contDiff.comp hφ)
      (hφc.comp_left (map_zero _)) ((tsupport_comp_subset (map_zero _) φ).trans hφU)
    simp only [Complex.real_smul]
    refine hc.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact integral_test_identity hK hU hKU e (hA i j) (hB i j) (hu i) (huK i) hφ
  obtain ⟨L, w, hL, hLU, hws, hwu, hwg⟩ := exists_smooth_graph_approximation_of_local
    one_le_two (by simp) hK hU hKU e hA' hB' hu hg huK hgK hw'
  refine ⟨K ∪ L, w, hK.union hL, subset_union_left, union_subset hKU hLU, ?_, hwu, hwg⟩
  exact fun n i ↦ ⟨(hws n i).1, (hws n i).2.1, (hws n i).2.2.trans subset_union_right⟩

end DiracSmoothing
