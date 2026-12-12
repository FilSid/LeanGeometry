module

public import LeanGeometry.GMT.QValued.DLSVariationIntegrable
public import LeanGeometry.GMT.QValued.DLSVariationField

/-! # Integrability of both first variation terms under DLS (3.4) -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {ψ : Source m × Source n → Source n} {C : ℝ≥0} {t : ℝ}

/-- The spatial derivative term of the test field in (3.5). -/
@[expose] def dlsOuterSpatial (ψ : Source m × Source n → Source n) (x : Source m)
    (b : Fin Q → Source n) (M : Fin Q → Source m →L[ℝ] Source n) : ℝ :=
  ∑ i, ∑ j, ⟪M i (EuclideanSpace.single j 1),
    fderiv ℝ (fun y => ψ (y,b i)) x (EuclideanSpace.single j 1)⟫

/-- The vertical derivative term of the test field in (3.5). -/
@[expose] def dlsOuterVertical (ψ : Source m × Source n → Source n) (x : Source m)
    (b : Fin Q → Source n) (M : Fin Q → Source m →L[ℝ] Source n) : ℝ :=
  ∑ i, ∑ j, ⟪M i (EuclideanSpace.single j 1),
    fderiv ℝ (fun v => ψ (x,v)) (b i) (M i (EuclideanSpace.single j 1))⟫

private theorem differential_memLp (h : DLSOuterField ψ C) (hb : IsBounded (Ω : Set (Source m)))
    {u v : Source m → Source n} (hu : MemLp u 2 μΩ) (hv : MemLp v 2 μΩ) (j : Fin m) :
    MemLp (fun x => fderiv ℝ (fun y => ψ (y,u x)) x (EuclideanSpace.single j 1)) 2 μΩ ∧
    MemLp (fun x => fderiv ℝ (fun w => ψ (x,w)) (u x) (v x)) 2 μΩ := by
  let : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let e : Source m := EuclideanSpace.single j 1
  have h₁ : Continuous (fun p : Source m × Source n => fderiv ℝ (fun y => ψ (y,p.2)) p.1 e) := by
    have he (p : Source m × Source n) : fderiv ℝ (fun y => ψ (y,p.2)) p.1 e =
        fderiv ℝ ψ p (e,0) := by
      have hd := (h.1.differentiable one_ne_zero (p.1,p.2)).hasFDerivAt
      have hh := (hd.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).fderiv
      exact DFunLike.congr_fun hh e
    simp_rw [he]
    exact (h.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₂ : Continuous (fun p : (Source m × Source n) × Source n =>
      fderiv ℝ (fun w => ψ (p.1.1,w)) p.1.2 p.2) := by
    have he (p : (Source m × Source n) × Source n) :
        fderiv ℝ (fun w => ψ (p.1.1,w)) p.1.2 p.2 = fderiv ℝ ψ p.1 (0,p.2) := by
      have hh := ((h.1.differentiable one_ne_zero (p.1.1,p.1.2)).hasFDerivAt.comp p.1.2
        (hasFDerivAt_prodMk_right p.1.1 p.1.2)).fderiv
      exact DFunLike.congr_fun hh p.2
    simp_rw [he]
    exact ((h.1.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
      (continuous_const.prodMk continuous_snd)
  have hm := aemeasurable_id.prodMk hu.aemeasurable
  constructor
  · apply (((memLp_const 1).add hu.norm).const_mul (C : ℝ)).mono'
      (h₁.measurable.comp_aemeasurable hm).aestronglyMeasurable
    refine Eventually.of_forall fun x => ((fderiv ℝ (fun y => ψ (y,u x)) x).le_opNorm _).trans ?_
    simpa [e] using! (h.2.1 x (u x))
  apply (hv.norm.const_mul (C : ℝ)).mono'
    (h₂.measurable.comp_aemeasurable (hm.prodMk hv.aemeasurable)).aestronglyMeasurable
  exact Eventually.of_forall fun x => ((fderiv ℝ (fun w => ψ (x,w)) (u x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.2.2 _ _) (norm_nonneg _))

theorem DLSOuterField.integrable_spatial (h : DLSOuterField ψ C)
    (hb : IsBounded (Ω : Set (Source m))) (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y) :
    Integrable (fun x => dlsOuterSpatial ψ x (a x) (L x)) μΩ := by
  refine integrableOn_dls_sheet_sum hb hf hd (fun x u M =>
    ∑ j, ⟪M (EuclideanSpace.single j 1),
      fderiv ℝ (fun y => ψ (y,u)) x (EuclideanSpace.single j 1)⟫) ?_
  intro u A hu hA
  apply integrable_finsetSum
  intro j _
  have hv := hA.continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ (Source n) (EuclideanSpace.single j 1))
  exact dls_integrable_inner hv (differential_memLp h hb hu hv j).1

theorem DLSOuterField.integrable_vertical (h : DLSOuterField ψ C)
    (hb : IsBounded (Ω : Set (Source m))) (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y) :
    Integrable (fun x => dlsOuterVertical ψ x (a x) (L x)) μΩ := by
  refine integrableOn_dls_sheet_sum hb hf hd (fun x u M =>
    ∑ j, ⟪M (EuclideanSpace.single j 1),
      fderiv ℝ (fun v => ψ (x,v)) u (M (EuclideanSpace.single j 1))⟫) ?_
  intro u A hu hA
  apply integrable_finsetSum
  intro j _
  have hv := hA.continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ (Source n) (EuclideanSpace.single j 1))
  exact dls_integrable_inner hv (differential_memLp h hb hu hv j).2

theorem DLSOuterField.integrable_quadratic (h : DLSOuterField ψ C)
    (hb : IsBounded (Ω : Set (Source m))) (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y) :
    Integrable (fun x => dlsSheetEnergy
      (fun i => dlsOuterDifferential ψ x (a x i) (L x i))) μΩ := by
  unfold dlsSheetEnergy
  apply integrable_finsetSum
  intro j _
  refine integrableOn_dls_sheet_sum hb hf hd (fun x u M =>
    ‖dlsOuterDifferential ψ x u M (EuclideanSpace.single j 1)‖ ^ 2) ?_
  intro u A hu hA
  have hv := hA.continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ (Source n) (EuclideanSpace.single j 1))
  obtain ⟨h₁,h₂⟩ := differential_memLp h hb hu hv j
  have hw := h₁.add h₂
  exact (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw

end LeanGeometry.QValued
