module

public import LeanGeometry.GMT.QValued.DLSVariationRadialData
public import LeanGeometry.GMT.QValued.DLSVariationLabels

/-! # Integrability of the normal derivative densities -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- The sheet labels and approximate derivative labels can be chosen in
L², simultaneously for every sheet. The matrix norm here is the operator norm. -/
theorem dls_memLp_derivative_labels (hb : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) :
    ∃ (b : Source m → Fin Q → Source n) (M : Source m → Fin Q → Source m →L[ℝ] Source n),
      (∀ i, MemLp (fun x => b x i) 2 μΩ) ∧
      (∀ i, MemLp (fun x => M x i) 2 μΩ) ∧
      ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (b x) (M x) x := by
  obtain ⟨b,M,hb',hM,hd⟩ := dls_measurable_derivative_labels hf
  obtain ⟨c,hc⟩ := hf.exists_least_bound Ω.isOpen hb
  refine ⟨b,M,fun i => ?_,fun i => ?_,hd⟩
  · apply (hf.probe_memLp (Sym.replicate Q 0)).mono' (hb' i).aestronglyMeasurable
    filter_upwards [hd] with x hx
    rw [(hasApproxQFDerivAt_iff.mp hx).1]
    refine le_of_sq_le_sq ?_ (show 0 ≤ dist (unorderedTuple (b x)) (Sym.replicate Q 0)
      from dist_nonneg)
    rw [dls_matching_zero_sq]
    exact Finset.single_le_sum (f := fun j => ‖b x j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have H (j : Fin m) : MemLp (fun x => M x i (e j)) 2 μΩ := by
    apply (hc.1.1 j).1.of_le
    · exact (((ContinuousLinearMap.apply ℝ (Source n) (e j)).continuous.measurable.comp_aemeasurable
        (hM i))).aestronglyMeasurable
    filter_upwards [hd,dls_partial_sq_eq_sheet_sum hb hf hc] with x hx hx'
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Real.norm_eq_abs,sq_abs,hx' _ _ hx]
    rw [show e j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply ..]
    exact Finset.single_le_sum (f := fun k => ‖M x k (EuclideanSpace.single j 1)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  let R (j : Fin m) := ContinuousLinearMap.smulRightL ℝ (Source m) (Source n)
    (PiLp.proj 2 (fun _ : Fin m => ℝ) j)
  have hsum := memLp_finsetSum Finset.univ (fun j _ => (H j).continuousLinearMap_comp (R j))
  refine hsum.ae_eq (Eventually.of_forall fun x => ?_)
  apply ContinuousLinearMap.ext
  intro z
  rw [sum_apply]
  have he := congrArg (M x i) (e.sum_repr z)
  rw [map_sum] at he
  simpa only [map_smul] using! he

/-- Integrability of a sum over sheets is independent of the choice of
labels. It suffices to check the integrand with L² inputs. -/
theorem integrableOn_dls_sheet_sum (hb : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (F : Source m → Source n → (Source m →L[ℝ] Source n) → ℝ)
    (hF : ∀ (u : Source m → Source n) (A : Source m → Source m →L[ℝ] Source n),
      MemLp u 2 μΩ → MemLp A 2 μΩ → Integrable (fun y => F y (u y) (A y)) μΩ) :
    IntegrableOn (fun y => ∑ i, F y (a y i) (L y i)) (Ω : Set (Source m)) := by
  obtain ⟨b,M,hb',hM,he⟩ := dls_memLp_derivative_labels hb hf
  have H := integrable_finsetSum Finset.univ fun i _ => hF _ _ (hb' i) (hM i)
  apply H.congr
  filter_upwards [hd,he] with y hy hy'
  obtain ⟨σ,hσ,hσ'⟩ := hy'.unique hy
  rw [← hσ,← hσ']
  exact Equiv.sum_comp σ (fun j => F y (a y j) (L y j))

theorem dls_memLp_apply_bounded {A : Source m → Source m →L[ℝ] Source n}
    (hA : MemLp A 2 μΩ) {v : Source m → Source m} (hv : Measurable v)
    {B : ℝ} (hB : ∀ y, ‖v y‖ ≤ B) : MemLp (fun y => A y (v y)) 2 μΩ := by
  apply (hA.norm.mul_const B).mono'
  · have hc : Continuous (fun p : (Source m →L[ℝ] Source n) × Source m => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hc.measurable.comp_aemeasurable (hA.aemeasurable.prodMk hv.aemeasurable)).aestronglyMeasurable
  exact Eventually.of_forall fun y => ((A y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))

theorem dls_integrable_inner {u v : Source m → Source n}
    (hu : MemLp u 2 μΩ) (hv : MemLp v 2 μΩ) :
    Integrable (fun y => ⟪u y,v y⟫) μΩ :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)

theorem integrableOn_dlsNormalEnergy (hb : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y) (x : Source m) :
    IntegrableOn (fun y => dlsNormalEnergy x y (L y)) (Ω : Set (Source m)) := by
  refine integrableOn_dls_sheet_sum hb hf hd
    (fun y _ M => ‖M (dlsRadialUnit x y)‖ ^ 2) ?_
  intro u A _ hA
  have H := dls_memLp_apply_bounded hA (dlsRadialUnit_measurable x) (dlsRadialUnit_norm_le x)
  exact (memLp_two_iff_integrable_sq_norm H.aestronglyMeasurable).mp H

theorem integrableOn_dlsNormalPairing (hb : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y) (x : Source m) :
    IntegrableOn (fun y => dlsNormalPairing x y (a y) (L y)) (Ω : Set (Source m)) := by
  refine integrableOn_dls_sheet_sum hb hf hd
    (fun y u M => ⟪M (dlsRadialUnit x y),u⟫) ?_
  intro u A hu hA
  exact dls_integrable_inner
    (dls_memLp_apply_bounded hA (dlsRadialUnit_measurable x) (dlsRadialUnit_norm_le x)) hu

end LeanGeometry.QValued
