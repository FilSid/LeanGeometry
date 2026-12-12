module

public import LeanGeometry.GMT.QValued.DLSSliceField
import LeanGeometry.GMT.QValued.DLSVariationRadialTest
import LeanGeometry.GMT.QValued.DLSVariationIntegrable

/-! # The projected coordinate frame and its tangential density -/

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
attribute [local instance] matchingMetric
open TauCeti
open scoped NNReal

variable {n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

theorem dls_radial_unit_polar (x : X) (hr : 0 < r) (θ : S) :
    dlsRadialUnit x (x+r • θ.val) = θ.val := by
  rw [dlsRadialUnit,add_sub_cancel_left,norm_smul,norm_eq_of_mem_sphere θ,
    Real.norm_of_nonneg hr.le,mul_one,inv_smul_smul₀ hr.ne']

private theorem tangent_frame (θ : S) (A : X →L[ℝ] Source n) :
    ∑ j, ‖A (dlsSphereVector j θ)‖^2 =
      (∑ j, ‖A (e j)‖^2) - ‖A θ.val‖^2 := by
  have hn : (∑ j, θ.val j ^ 2) = 1 := by
    have he : ⟪θ.val,θ.val⟫ = (∑ j, θ.val j ^ 2) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [sq]
    rw [← he,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere θ,one_pow]
  have hi := dls_radial_inner_sum θ.val A (A θ.val)
  simp only [EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul,
    real_inner_self_eq_norm_sq] at hi
  simp only [dlsSphereVector,map_sub,map_smul,norm_sub_sq_real,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hn,hi]
  ring

/-- The projected coordinates form a Parseval frame for the tangent space. -/
theorem dls_sphere_frame_energy (M : Fin Q → X →L[ℝ] Source n)
    (x : X) (hr : 0 < r) (θ : S) :
    (∑ j, ∑ i, ‖M i (dlsSphereVector j θ)‖^2) =
      dlsSheetEnergy M - dlsNormalEnergy x (x+r • θ.val) M := by
  rw [Finset.sum_comm,dlsNormalEnergy,dls_radial_unit_polar x hr,dlsSheetEnergy,
    Finset.sum_comm (s := Finset.univ (α:=Fin m)),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => tangent_frame _ _

private theorem tangent_integrable (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (x : X) (j : Fin m) :
    IntegrableOn (fun y => ∑ i, ‖L y i (e j - (dlsRadialUnit x y) j • dlsRadialUnit x y)‖^2)
      (Ω : Set X) := by
  let v := fun y => e j - (dlsRadialUnit x y) j • dlsRadialUnit x y
  refine integrableOn_dls_sheet_sum hb hf hd (fun y _ A => ‖A (v y)‖^2) ?_
  intro u A _ hA
  have hv : Measurable v := measurable_const.sub
    ((((EuclideanSpace.proj j : X →L[ℝ] ℝ).measurable).comp
      (dlsRadialUnit_measurable x)).smul (dlsRadialUnit_measurable x))
  have hB (y) : ‖v y‖ ≤ 1+1 := by
    apply (norm_sub_le ..).trans
    rw [norm_smul]
    have h := dlsRadialUnit_norm_le x y
    exact add_le_add (by simp) ((mul_le_mul_of_nonneg_right
      ((PiLp.norm_apply_le _ _).trans h) (norm_nonneg _)).trans ((one_mul _).trans_le h))
  have h := dls_memLp_apply_bounded hA hv hB
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

/-- The common spherical majorants obtained from the approximate differential. -/
@[expose] def dlsSliceMajorant (x : X) (r : ℝ)
    (L : X → Fin Q → X →L[ℝ] Source n) (j : Fin m) (θ : S) : ℝ :=
  |r| * Real.sqrt (∑ i, ‖L (x+r • θ.val) i (dlsSphereVector j θ)‖^2)

theorem dls_slice_majorant_memLp [NeZero m] (hf : MemMetricSobolev (ball x R) 2 f)
    (hd : ∀ᵐ y ∂volume.restrict (ball x R), HasApproxQFDerivAt f (a y) (L y) y) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ j, MemLp (dlsSliceMajorant x r L j) 2 σ := by
  refine ae_all_iff.mpr fun j => ?_
  have h := tangent_integrable (Ω := ⟨ball x R,isOpen_ball⟩) isBounded_ball hf hd x j
  filter_upwards [(dls_integrable_spheres h).1,ae_restrict_mem measurableSet_Ioo] with r hi hr
  simp only [dls_radial_unit_polar x hr.1] at hi
  unfold dlsSliceMajorant dlsSphereVector
  apply MemLp.const_mul
  apply (memLp_two_iff_integrable_sq hi.aemeasurable.sqrt.aestronglyMeasurable).mpr
  apply hi.congr
  filter_upwards with θ
  exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

end LeanGeometry.QValued
