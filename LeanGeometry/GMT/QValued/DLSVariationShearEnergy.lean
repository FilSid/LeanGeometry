module

public import LeanGeometry.GMT.QValued.DLSVariationShearCompare
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Rank-one first variation and its quadratic remainder -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- The first variation tested along one moving direction. -/
@[expose] def dlsShearLinear (u : Source m →L[ℝ] ℝ) (w : Source m)
    (M : Fin Q → Source m →L[ℝ] Source n) : ℝ :=
  ∑ j, ∑ i, (2 * ⟪M i (EuclideanSpace.single j 1),
      M i (u (EuclideanSpace.single j 1) • w)⟫ -
    ‖M i (EuclideanSpace.single j 1)‖ ^ 2 * u w)

private def quadratic (u : Source m →L[ℝ] ℝ) (w : Source m)
    (M : Fin Q → Source m →L[ℝ] Source n) : ℝ :=
  ∑ j, ∑ i, ‖M i (u (EuclideanSpace.single j 1) • w)‖ ^ 2

private theorem expansion {u : Source m →L[ℝ] ℝ} {w : Source m} {t : ℝ}
    (h : 1/2 ≤ 1 + t * u w) (M : Fin Q → Source m →L[ℝ] Source n) :
    let J := 1 + t * u w
    J * dlsSheetEnergy (fun i => (M i).comp (dlsShear (-t / J) u w)) ≤
      dlsSheetEnergy M - t * dlsShearLinear u w M + 2*t^2 * quadratic u w M := by
  intro J
  have hp : 0 < J := by unfold J; linarith
  have ht : t ^ 2 / J ≤ 2*t ^ 2 := by
    rw [div_le_iff₀ hp,mul_right_comm]
    exact le_mul_of_one_le_left (sq_nonneg _) (show 1 ≤ 2 * J by unfold J; linarith)
  have hv (a b : Source n) :
      J * ‖a + (-t / J) • b‖ ^ 2 ≤
        ‖a‖ ^ 2 - t * (2 * ⟪a,b⟫ - ‖a‖ ^ 2 * u w) + 2*t^2 * ‖b‖ ^ 2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    refine le_trans (le_of_eq ?_) (add_le_add_right
      (mul_le_mul_of_nonneg_right ht (sq_nonneg ‖b‖)) _)
    have hn : J ≠ 0 := hp.ne'
    field_simp
    unfold J
    ring
  unfold dlsSheetEnergy dlsShearLinear quadratic
  simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply,dlsShear_apply,mul_smul,map_add,map_smul]
  exact hv _ _

private theorem shear_integrable (hb : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    {ρ : Source m → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (w : Source m) :
    Integrable (fun y => dlsShearLinear (fderiv ℝ ρ y) w (L y)) μΩ ∧
    Integrable (fun y => quadratic (fderiv ℝ ρ y) w (L y)) μΩ := by
  have he (v : Source m) : Continuous (fun y => fderiv ℝ ρ y v) :=
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK (v : Source m) : ∃ C, ∀ y, ‖fderiv ℝ ρ y v‖ ≤ C :=
    (he v).bounded_above_of_compact_support ((hc.fderiv ℝ).comp_left (g := fun u : Source m →L[ℝ] ℝ => u v) rfl)
  have hM (A : Source m → Source m →L[ℝ] Source n) (hA : MemLp A 2 μΩ) (j : Fin m) :
      MemLp (fun y => A y (fderiv ℝ ρ y (EuclideanSpace.single j 1) • w)) 2 μΩ := by
    obtain ⟨C,hC⟩ := hK (EuclideanSpace.single j 1)
    apply dls_memLp_apply_bounded hA
      (((he _).smul continuous_const).measurable) (B := C * ‖w‖)
    intro y
    change ‖fderiv ℝ ρ y (EuclideanSpace.single j 1) • w‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
  constructor
  · unfold dlsShearLinear
    apply integrable_finsetSum
    intro j _
    refine integrableOn_dls_sheet_sum hb hf hd (fun y _ A =>
      2 * ⟪A (EuclideanSpace.single j 1),A (fderiv ℝ ρ y (EuclideanSpace.single j 1) • w)⟫ -
      ‖A (EuclideanSpace.single j 1)‖ ^ 2 * fderiv ℝ ρ y w) ?_
    intro u A _ hA
    have hv := hA.continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ (Source n) (EuclideanSpace.single j 1))
    obtain ⟨C,hC⟩ := hK w
    exact ((dls_integrable_inner hv (hM _ hA j)).const_mul 2).sub
      (((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).mul_bdd
        (he w).aestronglyMeasurable (Eventually.of_forall hC))
  unfold quadratic
  apply integrable_finsetSum
  intro j _
  refine integrableOn_dls_sheet_sum hb hf hd (fun y _ A =>
    ‖A (fderiv ℝ ρ y (EuclideanSpace.single j 1) • w)‖ ^ 2) ?_
  intro u A _ hA
  have hv := hM _ hA j
  exact (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv

private theorem stationary (E A B : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, E ≤ E - t * A + 2*t^2 * B) : A = 0 := by
  let F (t : ℝ) := E - t * A + 2*t^2 * B
  have hmin : IsLocalMin F 0 := by
    change ∀ᶠ t in 𝓝 0, F 0 ≤ F t
    simpa [F] using h
  have hd : HasDerivAt F (-A) 0 := by
    have hi := hasDerivAt_id' (0 : ℝ)
    simpa [F] using! (((hi.mul_const A).const_sub E).add (((hi.pow 2).const_mul 2).mul_const B))
  exact neg_eq_zero.mp (hmin.hasDerivAt_eq_zero hd)

/-- The rank-one identity. The quadratic upper estimate gives a two-sided
minimum at zero without differentiating any inverse map in the parameter. -/
theorem dls_shear_variation (hb : IsBounded (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    {ρ : Source m → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {S : Set (Source m)} (hs : IsCompact S) (hsΩ : S ⊆ (Ω : Set (Source m)))
    (hvan : ∀ x ∉ S, ρ x = 0) {w : Source m} (hw : ‖w‖ = 1) :
    Integrable (fun y => dlsShearLinear (fderiv ℝ ρ y) w (L y)) μΩ ∧
    (∫ y, dlsShearLinear (fderiv ℝ ρ y) w (L y) ∂μΩ) = 0 := by
  have hc := HasCompactSupport.intro hs hvan
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hρ one_ne_zero
  have hE : Integrable (fun y => dlsSheetEnergy (L y)) μΩ :=
    (dls_dirichlet_of_approx hb hmin.choose_spec.1.1 hd).1
  obtain ⟨hi,hq⟩ := shear_integrable hb hmin.choose_spec.1.1 hd hρ hc w
  refine ⟨hi,stationary (∫ y, dlsSheetEnergy (L y) ∂μΩ) _
    (∫ y, quadratic (fderiv ℝ ρ y) w (L y) ∂μΩ) ?_⟩
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| * K < 1/2 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [ht] with t ht
  obtain ⟨hg,hle,hJ⟩ := dls_shear_compare hb hmin hd hρ hs hsΩ hvan hw hK ht
  have hdiff : Integrable (fun y => dlsSheetEnergy (L y) -
      t * dlsShearLinear (fderiv ℝ ρ y) w (L y)) μΩ := hE.sub (hi.const_mul t)
  have H := integral_mono hg (hdiff.fun_add (hq.const_mul (2*t^2)))
    (fun y => expansion (hJ y) (L y))
  rw [integral_add hdiff (hq.const_mul _),
    integral_sub hE (hi.const_mul _),integral_const_mul,integral_const_mul] at H
  exact hle.trans H

end LeanGeometry.QValued
