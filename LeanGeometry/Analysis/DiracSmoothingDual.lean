module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import LeanGeometry.Analysis.DiracSmoothingDualGraph

/-!
# Uniform dual approximation of first-order operators

Integrate by parts for compactly supported inputs and locally `C¹` tests. Graph
convergence for the transpose then gives uniform control of the errors on both
ordinary tests and images of tests. Only the undifferentiated test norms occur
in the estimates.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace DiracSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I J D : Type*} [Fintype D] {K U L : Set E}

private def actionTerm (e : D → E) (a : D → E → ℂ) (b v : E → ℂ) (x : E) : ℂ :=
  (∑ d, a d x * fderiv ℝ v x (e d)) + b x * v x

private def transposeTerm (e : D → E) (a : D → E → ℂ) (b w : E → ℂ) (x : E) : ℂ :=
  (∑ d, -a d x * fderiv ℝ w x (e d)) + (b x - ∑ d, fderiv ℝ (a d) x (e d)) * w x

private theorem actionTerm_continuousOn (hU : IsOpen U) (e : D → E)
    {a : D → E → ℂ} {b v : E → ℂ} (ha : ∀ d, ContDiffOn ℝ 1 (a d) U)
    (hb : ContinuousOn b U) (hv : ContDiffOn ℝ 1 v U) :
    ContinuousOn (actionTerm e a b v) U :=
  (continuousOn_finsetSum _ fun d _ ↦ (ha d).continuousOn.mul
    ((hv.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).add
    (hb.mul hv.continuousOn)

private theorem transposeTerm_continuousOn (hU : IsOpen U) (e : D → E)
    {a : D → E → ℂ} {b w : E → ℂ} (ha : ∀ d, ContDiffOn ℝ 1 (a d) U)
    (hb : ContinuousOn b U) (hw : ContDiff ℝ 1 w) :
    ContinuousOn (transposeTerm e a b w) U :=
  (continuousOn_finsetSum _ fun d _ ↦ (ha d).continuousOn.neg.mul
    ((hw.continuous_fderiv one_ne_zero).continuousOn.clm_apply continuousOn_const)).add
    ((hb.sub (continuousOn_finsetSum _ fun d _ ↦
      ((ha d).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).mul
        hw.continuous.continuousOn)

private theorem transposeTerm_zero (e : D → E) (a : D → E → ℂ) (b : E → ℂ)
    {w : E → ℂ} {x : E} (hx : x ∉ tsupport w) : transposeTerm e a b w x = 0 := by
  simp only [transposeTerm, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx,
    zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

private theorem product_derivative (hU : IsOpen U) {a w : E → ℂ}
    (ha : ContDiffOn ℝ 1 a U) (hw : ContDiff ℝ 1 w) (hwU : tsupport w ⊆ U)
    (x e : E) :
    fderiv ℝ (fun y ↦ w y * a y) x e =
      a x * fderiv ℝ w x e + fderiv ℝ a x e * w x := by
  by_cases hx : x ∈ U
  · rw [fderiv_fun_mul (hw.differentiable one_ne_zero x)
      (ha.differentiableOn_one.differentiableAt (hU.mem_nhds hx))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · have hn := mt (@hwU x) hx
    have hna : x ∉ tsupport (fun y ↦ w y * a y) := fun h ↦ hn (tsupport_mul_subset_left h)
    simp only [fderiv_of_notMem_tsupport ℝ hna, fderiv_of_notMem_tsupport ℝ hn,
      image_eq_zero_of_notMem_tsupport hn, zero_apply, mul_zero, add_zero]

private theorem product_smooth (hU : IsOpen U) {a w : E → ℂ}
    (ha : ContDiffOn ℝ 1 a U) (hw : ContDiff ℝ 1 w) (hwU : tsupport w ⊆ U) :
    ContDiff ℝ 1 (fun y ↦ w y * a y) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact hw.contDiffAt.mul ((ha x hx).contDiffAt (hU.mem_nhds hx))
  have hn := mt (@hwU x) hx
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hn] with y hy
  simp only [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport w from hy), zero_mul]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] in
private theorem integrable_product (hL : IsCompact L) (hLU : L ⊆ U) {f g : E → ℂ}
    (hf : ContinuousOn f U) (hfL : Function.support f ⊆ L) (hg : ContinuousOn g U) :
    Integrable (fun x ↦ f x * g x) μ :=
  (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left f g).trans hfL)).mp
    (((hf.mul hg).mono hLU).integrableOn_compact hL)

variable [FiniteDimensional ℝ E]

private theorem integral_actionTerm (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U)
    (e : D → E) {a : D → E → ℂ} {b v w : E → ℂ}
    (ha : ∀ d, ContDiffOn ℝ 1 (a d) U) (hb : ContinuousOn b U)
    (hw : ContDiff ℝ 1 w) (hwL : tsupport w ⊆ L) (hv : ContDiffOn ℝ 1 v U) :
    ∫ x, w x * actionTerm e a b v x ∂μ = ∫ x, transposeTerm e a b w x * v x ∂μ := by
  let F := fun d x ↦ w x * a d x
  let H := fun d x ↦ fderiv ℝ (F d) x (e d)
  have hF (d : D) : ContDiff ℝ 1 (F d) := product_smooth hU (ha d) hw (hwL.trans hLU)
  have hFL (d : D) : tsupport (F d) ⊆ L := tsupport_mul_subset_left.trans hwL
  have hH (d : D) : Continuous (H d) :=
    ((hF d).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hHL (d : D) : tsupport (H d) ⊆ L :=
    (tsupport_fderiv_apply_subset ℝ (e d)).trans (hFL d)
  have hleft (d : D) : Integrable (fun x ↦ F d x * fderiv ℝ v x (e d)) μ :=
    integrable_product hL hLU (hF d).continuous.continuousOn
      ((subset_tsupport _).trans (hFL d))
      ((hv.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have hright (d : D) : Integrable (fun x ↦ H d x * v x) μ :=
    integrable_product hL hLU (hH d).continuousOn
      ((subset_tsupport _).trans (hHL d)) hv.continuousOn
  have hlow : Integrable (fun x ↦ w x * (b x * v x)) μ :=
    integrable_product hL hLU hw.continuous.continuousOn
      ((subset_tsupport _).trans hwL) (hb.mul hv.continuousOn)
  have hparts (d : D) : ∫ x, F d x * fderiv ℝ v x (e d) ∂μ = -∫ x, H d x * v x ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := F d) (g := v)
      (hright d) (hleft d)
      (integrable_product hL hLU (hF d).continuous.continuousOn
        ((subset_tsupport _).trans (hFL d)) hv.continuousOn)
      (fun x _ ↦ (hF d).differentiable one_ne_zero x)
      (fun x hx ↦ hv.differentiableOn_one.differentiableAt (hU.mem_nhds (hLU (hFL d hx))))
  have htranspose (x : E) : transposeTerm e a b w x * v x =
      -(∑ d, H d x * v x) + w x * (b x * v x) := by
    simp only [H, F, product_derivative hU (ha _) hw (hwL.trans hLU), transposeTerm,
      ← Finset.sum_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
    ring
  have haction (x : E) : w x * actionTerm e a b v x =
      (∑ d, F d x * fderiv ℝ v x (e d)) + w x * (b x * v x) := by
    simp only [F, actionTerm, mul_add, Finset.mul_sum, mul_assoc]
  have hneg : Integrable (fun x ↦ -(∑ d, H d x * v x)) μ :=
    (integrable_finsetSum Finset.univ (fun d _ ↦ hright d)).neg
  simp_rw [haction, htranspose]
  rw [integral_add (integrable_finsetSum _ (fun d _ ↦ hleft d)) hlow,
    integral_add hneg hlow, integral_neg,
    integral_finsetSum _ (fun d _ ↦ hleft d), integral_finsetSum _ (fun d _ ↦ hright d)]
  simp only [hparts, Finset.sum_neg_distrib]

variable [Fintype I] [Fintype J]

/-- Integration by parts for a first-order system and its bilinear transpose.
The test need only be `C¹` near the support of the smooth input. -/
theorem integral_firstOrder_eq_integral_firstOrderTranspose
    (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U)
    (e : D → E) {A : I → J → D → E → ℂ} {B : I → J → E → ℂ}
    (hA : ∀ i j d, ContDiffOn ℝ 1 (A i j d) U) (hB : ∀ i j, ContinuousOn (B i j) U)
    {w : I → E → ℂ} {v : J → E → ℂ} (hw : ∀ i, ContDiff ℝ 1 (w i))
    (hwL : ∀ i, tsupport (w i) ⊆ L) (hv : ∀ j, ContDiffOn ℝ 1 (v j) U) :
    ∫ x, ∑ i, w i x * firstOrder e A B v i x ∂μ =
      ∫ x, ∑ j, firstOrderTranspose e A B w j x * v j x ∂μ := by
  let F := fun i j x ↦ w i x * actionTerm e (A i j) (B i j) (v j) x
  let G := fun j i x ↦ transposeTerm e (A i j) (B i j) (w i) x * v j x
  have hiF (i : I) (j : J) : Integrable (F i j) μ :=
    integrable_product hL hLU (hw i).continuous.continuousOn
      ((subset_tsupport _).trans (hwL i))
      (actionTerm_continuousOn hU e (hA i j) (hB i j) (hv j))
  have hiG (j : J) (i : I) : Integrable (G j i) μ := by
    refine integrable_product hL hLU
      (transposeTerm_continuousOn hU e (hA i j) (hB i j) (hw i)) ?_ (hv j).continuousOn
    intro x hx
    exact hwL i (by_contra fun hn ↦ hx (transposeTerm_zero _ _ _ hn))
  have heq (i : I) (j : J) : ∫ x, F i j x ∂μ = ∫ x, G j i x ∂μ :=
    integral_actionTerm hL hU hLU e (hA i j) (hB i j) (hw i) (hwL i) (hv j)
  have hf (i : I) (x : E) : w i x * firstOrder e A B v i x = ∑ j, F i j x :=
    Finset.mul_sum _ _ _
  have hg (j : J) (x : E) : firstOrderTranspose e A B w j x * v j x = ∑ i, G j i x :=
    Finset.sum_mul _ _ _
  simp_rw [hf, hg]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hiF i j)),
    integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun i _ ↦ hiG j i))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hiF _ j),
    integral_finsetSum _ (fun i _ ↦ hiG _ i), heq]
  exact Finset.sum_comm

section Pairing

variable {X M : Type*} [MeasurableSpace X] [Fintype M] {ν : Measure X} {S : Set X}

private theorem norm_integral_mul {f g : X → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ‖∫ x, f x * g x ∂ν‖ ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  rw [← toReal_eNorm, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans ?_)
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) zero_lt_one

private theorem pairing_restrict {f : M → X → ℂ} (hfS : ∀ i, Function.support (f i) ⊆ S)
    (T : M → X → ℂ) :
    ∫ x in S, ∑ i, f i x * T i x ∂ν = ∫ x, ∑ i, f i x * T i x ∂ν := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h0 (i : M) := Function.notMem_support.mp (mt (@hfS i x) hx)
  simp only [h0, zero_mul, Finset.sum_const_zero]

private theorem exists_pairing_control {f : M → X → ℂ} {w : ℕ → M → X → ℂ}
    (hf : ∀ i, MemLp (f i) 2 ν) (hfS : ∀ i, Function.support (f i) ⊆ S)
    (hw : ∀ n i, MemLp (w n i) 2 (ν.restrict S))
    (hwS : ∀ n i, Function.support (w n i) ⊆ S)
    (ht : ∀ i, Tendsto (fun n ↦ eLpNorm (w n i - f i) 2 ν) atTop (𝓝 0)) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
      ∀ n (T : M → X → ℂ), (∀ i, MemLp (T i) 2 (ν.restrict S)) →
        ‖(∫ x, ∑ i, f i x * T i x ∂ν) - (∫ x, ∑ i, w n i x * T i x ∂ν)‖ ≤
          c n * ∑ i, (eLpNorm (T i) 2 (ν.restrict S)).toReal := by
  let z := fun i n ↦ (eLpNorm (w n i - f i) 2 (ν.restrict S)).toReal
  refine ⟨fun n ↦ ∑ i, z i n, ?_, ?_⟩
  · have hz (i : M) : Tendsto (z i) atTop (𝓝 0) := by
      have hs : Tendsto (fun n ↦ eLpNorm (w n i - f i) 2 (ν.restrict S)) atTop (𝓝 0) :=
        tendsto_const_nhds.squeeze (ht i) (fun _ ↦ zero_le)
          (fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
      simpa only [ENNReal.toReal_zero] using!
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := z) (a := fun _ ↦ 0) Finset.univ fun i _ ↦ hz i)
  intro n T hT
  have hi (i : M) : Integrable (fun x ↦ f i x * T i x) (ν.restrict S) :=
    ((hf i).restrict S).integrable_mul (hT i)
  have hj (i : M) : Integrable (fun x ↦ w n i x * T i x) (ν.restrict S) :=
    (hw n i).integrable_mul (hT i)
  rw [← pairing_restrict hfS T, ← pairing_restrict (hwS n) T,
    integral_finsetSum _ (fun i _ ↦ hi i), integral_finsetSum _ (fun i _ ↦ hj i),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_sub_rev, ← integral_sub (hj i) (hi i)]
  simp_rw [← sub_mul]
  refine (norm_integral_mul ((hw n i).sub ((hf i).restrict S)) (hT i)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j ↦ z j n) (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_univ i)) ENNReal.toReal_nonneg

private theorem tendsto_of_sub_bound {a : ℂ} {s : ℕ → ℂ} {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) {b : ℝ} (h : ∀ n, ‖a - s n‖ ≤ c n * b) :
    Tendsto s atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := hc.mul_const b
  rw [zero_mul] at ht
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (norm_sub_rev _ _).le.trans (h n)) ht

end Pairing

/-- **Uniform dual approximation for a first-order system.** For each tolerance,
one smooth compactly supported input works simultaneously against all `L²` tests
and against the images of all local `C¹` tests. The latter error is controlled
by the sum of the `L²` norms of the tests themselves on a fixed compact set. -/
theorem exists_smooth_dual_approximation
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (e : D → E) {A : I → J → D → E → ℂ} {B : I → J → E → ℂ}
    (hA : ∀ i j d, ContDiffOn ℝ 1 (A i j d) U) (hB : ∀ i j, ContinuousOn (B i j) U)
    {u : I → E → ℂ} {g : J → E → ℂ} (hu : ∀ i, MemLp (u i) 2 μ)
    (hg : ∀ j, MemLp (g j) 2 μ) (huK : ∀ i, Function.support (u i) ⊆ K)
    (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hw : ∀ j (φ : E → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, φ y * g j y ∂μ = ∑ i, ∫ y, u i y *
        ((∑ d, A i j d y * fderiv ℝ φ y (e d)) + B i j y * φ y) ∂μ) :
    ∃ L : Set E, IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ w : I → E → ℂ,
        (∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ L) ∧
        (∀ T : I → E → ℂ, (∀ i, MemLp (T i) 2 (μ.restrict L)) →
          ‖(∫ x, ∑ i, u i x * T i x ∂μ) - (∫ x, ∑ i, w i x * T i x ∂μ)‖ ≤
            ε * ∑ i, (eLpNorm (T i) 2 (μ.restrict L)).toReal) ∧
        ∀ v : J → E → ℂ, (∀ j, ContDiffOn ℝ 1 (v j) U) →
          ‖(∫ x, ∑ i, u i x * firstOrder e A B v i x ∂μ) -
            (∫ x, ∑ i, w i x * firstOrder e A B v i x ∂μ)‖ ≤
            ε * ∑ j, (eLpNorm (v j) 2 (μ.restrict L)).toReal := by
  obtain ⟨L, w, hL, hKL, hLU, hws, hwu, hwg⟩ :=
    exists_smooth_transpose_graph_approximation hK hU hKU e hA hB hu hg huK hgK hw
  have hm {f : E → ℂ} (hf : ContinuousOn f U) : MemLp f 2 (μ.restrict L) :=
    (hf.mono hLU).memLp_restrict_of_subset_isCompact hL hL.measurableSet Subset.rfl 2
  have hwd (n : ℕ) (i : I) : ContDiff ℝ 1 (w n i) := (hws n i).1.of_le (by simp)
  have hwL (n : ℕ) (i : I) : tsupport (w n i) ⊆ L := (hws n i).2.2
  let G := fun n ↦ firstOrderTranspose e A B (w n)
  have hG (n : ℕ) (j : J) : MemLp (G n j) 2 (μ.restrict L) :=
    hm (continuousOn_finsetSum _ fun i _ ↦
      transposeTerm_continuousOn hU e (hA i j) (hB i j) (hwd n i))
  have hGL (n : ℕ) (j : J) : Function.support (G n j) ⊆ L := by
    intro x hx
    by_contra hn
    exact hx (Finset.sum_eq_zero fun i _ ↦
      transposeTerm_zero e (A i j) (B i j) (mt (@hwL n i x) hn))
  obtain ⟨c, hc, huc⟩ := exists_pairing_control (w := w) hu (fun i ↦ (huK i).trans hKL)
    (fun n i ↦ hm (hwd n i).continuous.continuousOn)
    (fun n i ↦ (subset_tsupport _).trans (hwL n i)) hwu
  obtain ⟨d, hd, hgd⟩ := exists_pairing_control hg (fun j ↦ (hgK j).trans hKL) hG hGL hwg
  refine ⟨L, hL, hKL, hLU, fun ε hε ↦ ?_⟩
  obtain ⟨n, hcn, hdn⟩ := ((hc.eventually_le_const hε).and (hd.eventually_le_const hε)).exists
  refine ⟨w n, hws n, fun T hT ↦ ?_, fun v hv ↦ ?_⟩
  · exact (huc n T hT).trans
      (mul_le_mul_of_nonneg_right hcn (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
  have hv₂ (j : J) := hm (hv j).continuousOn
  have hDv (i : I) : MemLp (firstOrder e A B v i) 2 (μ.restrict L) :=
    hm (continuousOn_finsetSum _ fun j _ ↦
      actionTerm_continuousOn hU e (hA i j) (hB i j) (hv j))
  have hp (m : ℕ) : ∫ x, ∑ i, w m i x * firstOrder e A B v i x ∂μ =
      ∫ x, ∑ j, G m j x * v j x ∂μ :=
    integral_firstOrder_eq_integral_firstOrderTranspose hL hU hLU e hA hB (hwd m) (hwL m) hv
  have hlimit : ∫ x, ∑ i, u i x * firstOrder e A B v i x ∂μ =
      ∫ x, ∑ j, g j x * v j x ∂μ := by
    have h₁ := tendsto_of_sub_bound hc (fun m ↦ huc m (firstOrder e A B v) hDv)
    have h₂ := tendsto_of_sub_bound hd (fun m ↦ hgd m v hv₂)
    exact tendsto_nhds_unique (h₁.congr hp) h₂
  rw [hlimit, hp n]
  exact (hgd n v hv₂).trans
    (mul_le_mul_of_nonneg_right hdn (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))

end DiracSmoothing
