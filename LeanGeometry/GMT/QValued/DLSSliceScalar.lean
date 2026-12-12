module

public import LeanGeometry.GMT.QValued.DLSSliceDense
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Spherical weak derivatives of scalar restrictions -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace ENNReal

variable {m : ℕ} {x : Source m} {r R : ℝ}
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

variable {u : Source m → ℝ} {G : Source m → Source m}

theorem dlsSphereVector_continuous (j : Fin m) : Continuous (dlsSphereVector j) := by
  have h : Continuous (fun θ : S => θ.val j) :=
    (EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  exact continuous_const.sub (h.smul continuous_subtype_val)

theorem dls_sphere_test_continuous (j : Fin m) {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun θ : S => ((m:ℝ)-1)*θ.val j*φ θ.val -
      fderiv ℝ φ θ.val (dlsSphereVector j θ)) := by
  have h : Continuous (fun θ : S => θ.val j) :=
    (EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  exact ((continuous_const.mul h).mul (hφ.continuous.comp continuous_subtype_val)).sub
    (((hφ.continuous_fderiv (by simp)).comp continuous_subtype_val).clm_apply
      (dlsSphereVector_continuous j))

theorem dls_sphere_integrable_mul {g φ : S → ℝ} (hg : Integrable g σ) (hφ : Continuous φ) :
    Integrable (fun θ => g θ * φ θ) σ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact hg.mul_bdd hφ.aestronglyMeasurable (.of_forall fun θ => hC θ (mem_univ _))

/-- Tangential derivative in the projected coordinate direction,
expressed on the unit sphere. -/
@[expose] def dlsSlicePartial (x : X) (r : ℝ) (G : X → X) (j : Fin m) (θ : S) :=
  r * ⟪G (x + r • θ.val),dlsSphereVector j θ⟫

theorem dls_memLp_slicePartial (hG : MemLp (dlsSphereSlice x r G) 2 σ) (j : Fin m) :
    MemLp (dlsSlicePartial x r G j) 2 σ := by
  have hc := dlsSphereVector_continuous j
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  apply MemLp.const_mul
  apply (hG.norm.mul_const B).mono'
    (hG.aestronglyMeasurable.inner hc.aestronglyMeasurable)
  filter_upwards with θ
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (hB θ (mem_univ _)) (norm_nonneg _))

private theorem slice_rescale (x : X) (hr : 0 < r) (θ : S) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (j : Fin m) (u : X → ℝ) (G : X → X) :
    dlsSliceForm x j u G (fun z => φ (r⁻¹ • (z - x))) (x + r • θ.val) =
      r * (dlsSlicePartial x r G j θ * φ θ.val - dlsSphereSlice x r u θ *
        (((m:ℝ)-1)*θ.val j*φ θ.val - fderiv ℝ φ θ.val (dlsSphereVector j θ))) := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) (x + r • θ.val)).sub_const x).const_smul r⁻¹)
  have hh := (hφ.differentiable (by simp) _).hasFDerivAt.comp _ h
  have he : fderiv ℝ (fun z => φ (r⁻¹ • (z - x))) (x + r • θ.val) =
      (fderiv ℝ φ θ.val).comp (r⁻¹ • ContinuousLinearMap.id ℝ X) := by
    simpa only [Function.comp_def,Pi.smul_apply,id_eq,add_sub_cancel_left,inv_smul_smul₀ hr.ne'] using hh.fderiv
  rw [dlsSliceForm,he,dlsSliceField_polar,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  simp only [dlsSlicePartial,dlsSphereSlice,real_inner_smul_right,PiLp.smul_apply,
    smul_eq_mul,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul]
  field_simp
  ring

/-- The weak gradient of an ambient L² Sobolev function restricts by
orthogonal projection, with one factor of the radius on the unit sphere. -/
theorem dls_scalar_sphere_restriction [NeZero m]
    (hu : MemLp u 2 (volume.restrict (ball x R)))
    (hG : MemLp G 2 (volume.restrict (ball x R)))
    (hd : ∀ k, IsWeakPartial (ball x R) u (fun y => G y k) k) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), MemLp (dlsSphereSlice x r u) 2 σ ∧
      ∀ j, MemLp (dlsSlicePartial x r G j) 2 σ ∧
        IsWeakSpherePartial (dlsSphereSlice x r u) (dlsSlicePartial x r G j) j := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_memLp_sphere hu,
    dls_memLp_sphere_vector hG,ae_all_iff.mpr (dls_ae_slice_form_all hu hG hd)]
      with r hr hu' hG' he
  refine ⟨hu',fun j => ⟨dls_memLp_slicePartial hG' j,?_⟩⟩
  intro φ hφ
  have hi := dls_sphere_integrable_mul ((dls_memLp_slicePartial hG' j).integrable
    (by norm_num)) (hφ.continuous.comp continuous_subtype_val)
  have hi' := dls_sphere_integrable_mul (hu'.integrable (by norm_num))
    (dls_sphere_test_continuous j hφ)
  have h := he j (fun z => φ (r⁻¹ • (z - x))) (by fun_prop)
  simp_rw [slice_rescale x hr.1 _ hφ] at h
  simp only [Function.comp_apply] at hi
  rw [integral_const_mul,integral_sub hi hi'] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr.1.ne')

end LeanGeometry.QValued
