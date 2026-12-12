module

public import LeanGeometry.GMT.QValued.DLSHomogeneity
public import LeanGeometry.GMT.QValued.DLSVariationLocal
import LeanGeometry.GMT.QValued.DLSJoin

/-! # Target dilation, variational trace and Dirichlet energy -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)} {x c y : Source m} {r k s R : ℝ}
local notation "X" => Source m
local notation "μU" => volume.restrict (U : Set (Source m))

variable {b : Fin m → Source m → ℝ} {p : ℝ≥0∞}

/-- Scale all sheets of a map by a common factor. -/
@[expose] def dlsScaleTarget (k : ℝ) (f : X → Sym (Source n) Q) :=
  fun y => dilate k (f y)

theorem dls_scale_cancel (hk : 0 < k) (f : X → Sym (Source n) Q) :
    dlsScaleTarget k⁻¹ (dlsScaleTarget k f) = f := by
  funext y
  simp [dlsScaleTarget,dilate_mul,hk.ne']

theorem dls_scale_probe (hk : 0 < k) (T : Sym (Source n) Q) (P : Sym (Source n) Q) :
    matchingDist (dilate k P) T = k * matchingDist P (dilate k⁻¹ T) := by
  have he := dls_matchingDist_dilate k P (dilate k⁻¹ T)
  rwa [dilate_mul,mul_inv_cancel₀ hk.ne',dilate_one,abs_of_pos hk] at he

theorem IsSobolevBound.scaleTarget (hf : IsSobolevBound Ω p f b) (hk : 0 < k) :
    IsSobolevBound Ω p (dlsScaleTarget k f) (fun j y => k * b j y) := by
  constructor
  · intro j
    exact ⟨(hf.1 j).1.const_mul _,(hf.1 j).2.mono fun _ h => mul_nonneg hk.le h⟩
  intro T
  simp_rw [dlsScaleTarget,dls_scale_probe hk]
  refine ⟨(hf.2 _).1.const_mul _,fun j => ?_⟩
  obtain ⟨v,hv,hd,hle⟩ := (hf.2 (dilate k⁻¹ T)).2 j
  refine ⟨_,hv.const_mul k,?_,?_⟩
  · intro φ hφ hc hs
    simp only [mul_assoc,integral_const_mul,hd φ hφ hc hs,mul_neg]
  filter_upwards [hle] with y hy
  rw [abs_mul,abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left hy hk.le

theorem IsLeastSobolevBound.scaleTarget (hf : IsLeastSobolevBound Ω p f b) (hk : 0 < k) :
    IsLeastSobolevBound Ω p (dlsScaleTarget k f) (fun j y => k * b j y) := by
  refine ⟨hf.1.scaleTarget hk,?_⟩
  intro d hd j
  have h := hd.scaleTarget (inv_pos.mpr hk)
  rw [dls_scale_cancel hk] at h
  filter_upwards [hf.2 _ h j] with y hy using (le_inv_mul_iff₀ hk).mp hy

theorem HasDirichletEnergy.scaleTarget {D : ℝ} (hf : HasDirichletEnergy Ω f D)
    (hk : 0 < k) : HasDirichletEnergy Ω (dlsScaleTarget k f) (k^2 * D) := by
  obtain ⟨_,b,hb,rfl⟩ := hf
  have h := hb.scaleTarget hk
  refine ⟨h.1.memMetric (by norm_num),_,h,?_⟩
  simp only [mul_pow,← Finset.mul_sum,integral_const_mul]

theorem SameSobolevTrace.scaleTarget (h : SameSobolevTrace Ω f g) (hk : 0 < k) :
    SameSobolevTrace Ω (dlsScaleTarget k f) (dlsScaleTarget k g) := by
  intro T
  obtain ⟨w,hw⟩ := h (dilate k⁻¹ T)
  refine ⟨k • w,?_⟩
  rw [map_smul]
  apply (Lp.coeFn_smul _ _).trans
  filter_upwards [hw] with y hy
  rw [Pi.smul_apply,smul_eq_mul,hy,mul_sub,dlsScaleTarget,dlsScaleTarget,
    dls_scale_probe hk,dls_scale_probe hk]

theorem IsDirMinimizing.scaleTarget (h : IsDirMinimizing Ω f) (hk : 0 < k) :
    IsDirMinimizing Ω (dlsScaleTarget k f) := by
  obtain ⟨D,hD,hbest⟩ := h
  refine ⟨_,hD.scaleTarget hk,?_⟩
  intro g d hd ht
  have hh := ht.scaleTarget (inv_pos.mpr hk)
  rw [dls_scale_cancel hk] at hh
  have he := hbest _ _ (hd.scaleTarget (inv_pos.mpr hk)) hh
  rw [inv_pow] at he
  exact (le_inv_mul_iff₀ (by positivity)).mp he

end LeanGeometry.QValued
