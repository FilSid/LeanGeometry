module

public import LeanGeometry.Huisken1990.ChartDivergence
public import LeanGeometry.Huisken1990.FirstVariation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Integration of the first variation on a coordinate patch

Cutoffs live on the parameter space. This preserves multiplicity at self intersections.
The derivative of the cutoff is the term that must cancel on summing a partition of unity.
-/

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace LeanGeometry.Huisken1990

variable {ι X E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] in
private theorem cutoff_integral_divergence [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] (e : ι → X) {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) {B : ι → X → ℝ} (hB : ∀ i, ContDiff ℝ 1 (B i)) :
    (∫ x, χ x * ∑ i, fderiv ℝ (B i) x (e i) ∂μ) =
      -(∫ x, ∑ i, fderiv ℝ χ x (e i) * B i x ∂μ) := by
  have hi (i : ι) : Integrable (fun x => χ x * fderiv ℝ (B i) x (e i)) μ :=
    (hχ.continuous.mul (((hB i).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hj (i : ι) : Integrable (fun x => fderiv ℝ χ x (e i) * B i x) μ :=
    (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (hB i).continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ (e i)).mul_right)
  have hk (i : ι) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (hj i) (hi i) ((hχ.continuous.mul (hB i).continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hχ.differentiable_one x) (fun x _ => (hB i).differentiable_one x)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i)]
  simp only [hk, Finset.sum_neg_distrib]

/-- The trace of the derivative of the outward normal against the dual tangent frame. -/
@[expose] public noncomputable def spatialChartMeanCurvature (F N : X → E) (e : ι → X) (x : X) : ℝ :=
  ∑ i, ⟪dualTangent (fun j => fderiv ℝ F x (e j)) i, fderiv ℝ N x (e i)⟫_ℝ

/-- The tangent gradient of a scalar cutoff, as an ambient vector along an immersion. -/
@[expose] public noncomputable def chartGradient (F : X → E) (e : ι → X) (χ : X → ℝ) (x : X) : E :=
  ∑ i, fderiv ℝ χ x (e i) • dualTangent (fun j => fderiv ℝ F x (e j)) i

/-- Integration by parts on a parametrized hypersurface chart. The cutoff can be
supported on just one sheet of an immersed surface. Both sides use the induced
area density, and `H` is computed from the immersion and its unit normal. -/
public theorem firstVariation_with_cutoff [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] (e : ι → X) {F N : X → E} {Y : E → E}
    (hF : ContDiff ℝ 2 F) (hN : Differentiable ℝ N) (hY : ContDiff ℝ 1 Y)
    (hframe : ∀ x, LinearIndependent ℝ (fun i => fderiv ℝ F x (e i)) ∧ ‖N x‖ = 1 ∧
      (∀ i, ⟪fderiv ℝ F x (e i), N x⟫_ℝ = 0) ∧
      Submodule.span ℝ (insert (N x) (range (fun i => fderiv ℝ F x (e i)))) = ⊤)
    {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) :
    (∫ x, χ x * (surfaceDensity F e x * ((∑ i, ⟪dualTangent (fun j => fderiv ℝ F x (e j)) i,
      fderiv ℝ Y (F x) (fderiv ℝ F x (e i))⟫_ℝ) - ⟪N x, Y (F x)⟫_ℝ *
      spatialChartMeanCurvature F N e x)) ∂μ) =
      -(∫ x, surfaceDensity F e x * ⟪chartGradient F e χ x, Y (F x)⟫_ℝ ∂μ) := by
  let B := fun i y => surfaceDensity F e y *
    ⟪dualTangent (fun j => fderiv ℝ F y (e j)) i, Y (F y)⟫_ℝ
  have hb (i : ι) : ContDiff ℝ 1 (B i) := contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_chartFlux e hF.contDiffAt hY.contDiffAt (hframe x).1 i
  have hd (x : X) (i : ι) :
      deriv (fun s : ℝ => B i (x + s • e i)) 0 = fderiv ℝ (B i) x (e i) := by
    have hl : HasDerivAt (fun s : ℝ => x + s • e i) (e i) 0 := by
      convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id 0).smul_const (e i)) using 1
      · rfl
      · simp
    have h : HasFDerivAt (B i) (fderiv ℝ (B i) x) (x + (0 : ℝ) • e i) := by
      simpa using ((hb i).differentiable_one x).hasFDerivAt
    exact (h.comp_hasDerivAt 0 hl).deriv
  calc
    _ = ∫ x, χ x * ∑ i, fderiv ℝ (B i) x (e i) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      congr 1
      simp_rw [← hd x]
      exact (chartDivergence e hF.contDiffAt (hN x) (hY.differentiable_one (F x))
        (Eventually.of_forall hframe)).symm
    _ = _ := by
      rw [cutoff_integral_divergence μ e hχ hc hb]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      simp only [B, chartGradient, sum_inner, real_inner_smul_left, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

private lemma continuous_tangent_div {P : Type*} [TopologicalSpace P] [Nonempty P] {n : ℕ}
    {F N : P → E} (b : P → OrthonormalBasis (Fin (n+1)) ℝ E) (hb : ∀ p, b p 0 = N p)
    (hF : Continuous F) (hN : Continuous N) {Y : E → E} (hY : ContDiff ℝ 1 Y) :
    Continuous (fun p => tangentialDivergence (b p) Y (F p)) := by
  let b₀ := b (Classical.choice ‹Nonempty P›)
  let L := fun p => fderiv ℝ Y (F p)
  have hL : Continuous L := (hY.continuous_fderiv one_ne_zero).comp hF
  have heq (p : P) : tangentialDivergence (b p) Y (F p) =
      (∑ i, ⟪b₀ i, L p (b₀ i)⟫_ℝ) - ⟪N p, L p (N p)⟫_ℝ := by
    have h := ((L p).toLinearMap.trace_eq_sum_inner (b p)).symm.trans
      ((L p).toLinearMap.trace_eq_sum_inner b₀)
    rw [Fin.sum_univ_succ] at h
    change _ + tangentialDivergence (b p) Y (F p) = _ at h
    rw [hb] at h
    exact eq_sub_of_add_eq' h
  simp_rw [heq]
  exact (continuous_finsetSum _ (fun i _ => continuous_const.inner (hL.clm_apply continuous_const))).sub
    (hN.inner (hL.clm_apply hN))

/-- A finite system of parametrizations and cutoffs for the induced area `J dμ`.
`changeArea` is the usual chart integration rule for continuous functions supported on
one patch. The gradient of each cutoff must agree with its coordinate derivative in
*every* patch, so the derivatives of the partition sum cancel on overlaps.

The construction of this data from a particular manifold atlas is independent of the
first variation: these fields specify positions, curvatures, weights and a measure. -/
public structure SurfaceIntegrationAtlas (κ : Type*) [Fintype κ] (n : ℕ) (P E : Type*)
    [TopologicalSpace P] [MeasurableSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure P) (F : P → E) (H J : P → ℝ) (b : P → OrthonormalBasis (Fin (n+1)) ℝ E) where
  chart : κ → (Fin n → ℝ) → P
  cover : ∀ p, ∃ i, p ∈ range (chart i)
  weight : κ → P → ℝ
  gradient : κ → P → E
  weight_cont : ∀ i, Continuous (weight i)
  gradient_cont : ∀ i, Continuous (gradient i)
  partition : ∀ p, ∑ i, weight i p = 1
  weight_support : ∀ i, Function.support (weight i) ⊆ range (chart i)
  gradient_support : ∀ i p, p ∉ range (chart i) → gradient i p = 0
  cutoff_compact : ∀ i, HasCompactSupport (weight i ∘ chart i)
  cutoff_smooth : ∀ i j, ContDiff ℝ 1 (weight i ∘ chart j)
  immersion_smooth : ∀ i, ContDiff ℝ 2 (F ∘ chart i)
  normal_smooth : ∀ i, Differentiable ℝ (fun x => b (chart i x) 0)
  adapted : ∀ i x, let v := fun j => fderiv ℝ (F ∘ chart i) x (Pi.single j 1)
                    let ν := b (chart i x) 0
                    LinearIndependent ℝ v ∧ (∀ j, ⟪v j, ν⟫_ℝ = 0) ∧
                      Submodule.span ℝ (insert ν (range v)) = ⊤
  curvature_chart : ∀ i x, H (chart i x) = spatialChartMeanCurvature (F ∘ chart i)
    (fun y => b (chart i y) 0) (fun j => Pi.single j 1) x
  gradient_chart : ∀ i j x, gradient i (chart j x) =
    chartGradient (F ∘ chart j) (fun k => Pi.single k 1) (weight i ∘ chart j) x
  changeArea : ∀ i (f : P → ℝ), Continuous f → Function.support f ⊆ range (chart i) →
    (∫ p, J p * f p ∂μ) = ∫ x, surfaceDensity (F ∘ chart i) (fun j => Pi.single j 1) x * f (chart i x)

namespace SurfaceIntegrationAtlas

variable {κ P : Type*} [Fintype κ] [TopologicalSpace P] [CompactSpace P] [Nonempty P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [IsFiniteMeasure μ] {n : ℕ}
  {F : P → E} {H J : P → ℝ} {b : P → OrthonormalBasis (Fin (n+1)) ℝ E}

omit [CompactSpace P] [Nonempty P] [BorelSpace P] [IsFiniteMeasure μ] in
/-- The derivatives of the partition add to zero in the actual immersed tangent space. -/
private lemma sum_gradient_eq_zero (A : SurfaceIntegrationAtlas κ n P E μ F H J b) (p : P) :
    ∑ i, A.gradient i p = 0 := by
  obtain ⟨j, x, rfl⟩ := A.cover p
  simp_rw [A.gradient_chart, chartGradient]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.sum_smul]
  have hd := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    ((A.cutoff_smooth i j).differentiable_one x).hasFDerivAt)
  have heq : (fun z => ∑ i, (A.weight i ∘ A.chart j) z) = fun _ => (1 : ℝ) :=
    funext fun z => A.partition (A.chart j z)
  rw [heq] at hd
  have hz := DFunLike.congr_fun (hd.unique (hasFDerivAt_const 1 x)) (Pi.single k 1)
  simp only [sum_apply, zero_apply] at hz
  rw [hz, zero_smul]

/-- The ordinary closed first variation follows by applying the compactly supported
chart calculation to the partition of unity. In particular no integration-by-parts
identity is required as an input of the atlas. -/
public theorem closedFirstVariation (A : SurfaceIntegrationAtlas κ n P E μ F H J b)
    (hF : Continuous F) (hN : Continuous (fun p => b p 0)) (hH : Continuous H) (hJ : Continuous J) :
    HasClosedFirstVariation μ F J H b := by
  intro Y hY
  let D := fun p => tangentialDivergence (b p) Y (F p) - H p * ⟪b p 0, Y (F p)⟫_ℝ
  let C := fun i p => ⟪A.gradient i p, Y (F p)⟫_ℝ
  have hd : Continuous D := (continuous_tangent_div b (fun _ => rfl) hF hN hY).sub
    (hH.mul (hN.inner (hY.continuous.comp hF)))
  have hC (i : κ) : Continuous (C i) := (A.gradient_cont i).inner (hY.continuous.comp hF)
  have piece (i : κ) : (∫ p, J p * (A.weight i p * D p) ∂μ) = -(∫ p, J p * C i p ∂μ) := by
    rw [A.changeArea i (fun p => A.weight i p * D p) ((A.weight_cont i).mul hd) (fun p hp => A.weight_support i (left_ne_zero_of_mul hp)),
      A.changeArea i _ (hC i) (fun p hp => by
        by_contra h
        exact hp (by simp [C, A.gradient_support i p h]))]
    let e : Fin n → (Fin n → ℝ) := fun j => Pi.single j 1
    have hframe := fun x => A.adapted i x
    have h := firstVariation_with_cutoff volume e (F := F ∘ A.chart i) (N := fun x => b (A.chart i x) 0)
      (A.immersion_smooth i) (A.normal_smooth i) hY
      (fun x => ⟨(hframe x).1, (b _).orthonormal.norm_eq_one 0, (hframe x).2⟩)
      (A.cutoff_smooth i i) (A.cutoff_compact i)
    convert h using 1
    · apply integral_congr_ae
      filter_upwards with x
      dsimp only [D, Function.comp_apply]
      rw [tangentialDivergence_eq_dual_trace (b _) _ (hframe x).1 (hframe x).2.1 (hframe x).2.2,
        A.curvature_chart i x]
      ring
    · simp only [C, A.gradient_chart, Function.comp_apply, e]
  have integ {f : P → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ p, ∑ i, J p * (A.weight i p * D p) ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      simp [← Finset.mul_sum, ← Finset.sum_mul, A.partition, D]
    _ = ∑ i, -(∫ p, J p * C i p ∂μ) := by
      rw [integral_finsetSum (f := fun i p => J p * (A.weight i p * D p)) Finset.univ (fun i _ => integ (hJ.mul ((A.weight_cont i).mul hd)))]
      simp only [piece]
    _ = 0 := by
      rw [Finset.sum_neg_distrib, ← integral_finsetSum (f := fun i p => J p * C i p) Finset.univ (fun i _ => integ (hJ.mul (hC i)))]
      simp [C, ← Finset.mul_sum, ← sum_inner, A.sum_gradient_eq_zero]

end SurfaceIntegrationAtlas
end LeanGeometry.Huisken1990
