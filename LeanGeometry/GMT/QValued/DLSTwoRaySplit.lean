module

public import LeanGeometry.GMT.QValued.DLSTwoRayWeights
public import LeanGeometry.GMT.QValued.DLSSobolevSplitting
import LeanGeometry.GMT.QValued.DLSLipschitzTest

/-! # Sobolev energy of pairs of factors along rays -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)


private theorem dist_zero_sum (A : Z) :
    dist A o ^ 2 = (A.val.map (fun y => ‖y‖ ^ 2)).sum := by
  have h := dls_matching_zero_sq (sheets A)
  rw [show unorderedTuple (sheets A) = A from Subtype.ext (ofFn_sheets _)] at h
  rw [← ofFn_sheets A,Multiset.map_coe,Multiset.sum_coe,← List.ofFn_comp',List.sum_ofFn]
  exact h

private def rayFactor (A : Z) (C : Sym Y K) (P : Z) : Sym Y K :=
  dilate (dlsRayScale A P) C

private theorem rayFactor_short {C : Sym Y K} {D : Sym Y L}
    (hA : A ≠ o) (h : A.val = C.val + D.val) (P T : Z) :
    matchingDist (rayFactor A C P) (rayFactor A C T)^2 +
    matchingDist (rayFactor A D P) (rayFactor A D T)^2 ≤ matchingDist P T ^ 2 := by
  have he : dist C (Sym.replicate K (0:Y)) ^ 2 +
      dist D (Sym.replicate L (0:Y)) ^ 2 = dist A o ^ 2 := by
    rw [dist_zero_sum,dist_zero_sum,dist_zero_sum,h,Multiset.map_add,Multiset.sum_add]
  let u := dlsRayScale A P
  let v := dlsRayScale A T
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg (dls_dilate_dist_le C u v) 2)
    (pow_le_pow_left₀ dist_nonneg (dls_dilate_dist_le D u v) 2)).trans ?_
  rw [mul_pow,mul_pow,← mul_add,he,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold u v dlsRayScale
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_nonneg (dist_nonneg (x:=A) (y:=o)),
    div_mul_cancel₀ _ (dist_ne_zero.mpr hA)]
  exact dist_dist_dist_le_left _ _ _

variable {b c d : Fin m → Source m → ℝ} {u : Source m → Sym (Source n) K}
  {v : Source m → Sym (Source n) L}

/-- A splitting that preserves labels up to a common nonnegative
dilation is short for energy on the region carrying that ray. -/
theorem dls_ray_factor_bound
    (hb : IsBounded (Ω : Set X)) (hf : IsSobolevBound Ω 2 f b)
    (hu : IsLeastSobolevBound Ω 2 u c) (hv : IsLeastSobolevBound Ω 2 v d)
    {C : Sym Y K} {D : Sym Y L} (hA : A ≠ o) (h : A.val = C.val + D.val)
    (j : Fin m) :
    ∀ᵐ y ∂μΩ, (∃ t : ℝ, 0 ≤ t ∧ f y = dilate t A ∧
      u y = dilate t C ∧ v y = dilate t D) →
      (c j y)^2 + (d j y)^2 ≤ (b j y)^2 := by
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  obtain ⟨_,_,hg,hh,hle⟩ := hf.short_pair (Ω:=Ω) hb hp (rayFactor_short hA h)
  filter_upwards [hle j, IsLeastSobolevBound.ae_eq_on_eq hb (hu.1.memMetric hp)
    (hg.1.memMetric hp) hu hg j, IsLeastSobolevBound.ae_eq_on_eq hb
    (hv.1.memMetric hp) (hh.1.memMetric hp) hv hh j] with y hy hyu hyv
  rintro ⟨t,ht,htf,htu,htv⟩
  rw [hyu (by rw [Function.comp_apply,rayFactor,htf,dlsRayScale_self hA ht,htu]),
    hyv (by rw [Function.comp_apply,rayFactor,htf,dlsRayScale_self hA ht,htv])]
  exact hy

theorem IsSobolevBound.lipschitz_sym (hf : IsSobolevBound Ω 2 f b)
    (hb : IsBounded (Ω : Set X)) {G : Z → Sym Y K} {κ : ℝ≥0} (hG : LipschitzWith κ G) :
    MemMetricSobolev Ω 2 (G ∘ f) := by
  refine IsSobolevBound.memMetric (b:=fun j y => (κ : ℝ) * b j y)
    ⟨fun j => ⟨(hf.1 j).1.const_mul _,(hf.1 j).2.mono fun y hy =>
      mul_nonneg κ.coe_nonneg hy⟩,fun T => ?_⟩ (by norm_num)
  have h : LipschitzWith κ (fun x => matchingDist (G x) T) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (dist_dist_dist_le_left (G x) (G y) T).trans (hG.dist_le_mul x y)
  exact hf.lipschitz_test (Ω := Ω) (by norm_num) hb h

theorem dls_split_energy_of_bound
    (hf : IsLeastSobolevBound Ω 2 f b) (hu : IsLeastSobolevBound Ω 2 u c)
    (hv : IsLeastSobolevBound Ω 2 v d)
    (hbound : ∀ j, ∀ᵐ y ∂μΩ, (c j y)^2 + (d j y)^2 ≤ (b j y)^2) :
    ∃ D D₁ D₂, HasDirichletEnergy Ω f D ∧ HasDirichletEnergy Ω u D₁ ∧
      HasDirichletEnergy Ω v D₂ ∧ D₁ + D₂ ≤ D := by
  refine ⟨_,_,_,⟨hf.1.memMetric (by norm_num),b,hf,rfl⟩,
    ⟨hu.1.memMetric (by norm_num),c,hu,rfl⟩,⟨hv.1.memMetric (by norm_num),d,hv,rfl⟩,?_⟩
  have hi : Integrable (fun y => ∑ j, (c j y)^2) μΩ :=
    integrable_finsetSum Finset.univ fun j _ => (hu.1.1 j).1.integrable_sq
  have hi' : Integrable (fun y => ∑ j, (d j y)^2) μΩ :=
    integrable_finsetSum Finset.univ fun j _ => (hv.1.1 j).1.integrable_sq
  rw [← integral_add hi hi']
  refine integral_mono_ae (hi.add hi')
    (integrable_finsetSum Finset.univ fun j _ => (hf.1.1 j).1.integrable_sq) ?_
  filter_upwards [ae_all_iff.mpr hbound] with y hy
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => hy j

end LeanGeometry.QValued
