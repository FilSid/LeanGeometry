module

public import LeanGeometry.GMT.QValued.DLSPairDensity
import LeanGeometry.GMT.QValued.DLSPairArea

/-! # Integrating the elliptic competitor through its branch points -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff ComplexConjugate
attribute [local instance] matchingMetric

variable {n k : ℕ}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔹c" => closedBall (0:X) 1
local notation "μ" => volume.restrict 𝔹
local notation "𝔻" => ball (0:ℂ) 1
local notation "e" => fun j : Fin 2 => EuclideanSpace.single j (1:ℝ)


variable {c : ℂ}

private theorem reciprocal_pullback (hk : 0 < k) (a : ℂ) :
    Integrable (fun x => dlsPowerJac k (dlsPlane.symm x) * ‖dlsPlane.symm x ^ k - a‖⁻¹) μ ∧
    (∫ x in 𝔹, dlsPowerJac k (dlsPlane.symm x) * ‖dlsPlane.symm x ^ k - a‖⁻¹) ≤
      (k:ℝ) * (2 * volume.real 𝔻) := by
  obtain ⟨hi,hle⟩ := dls_disk_reciprocal a
  let g (z : ℂ) := dlsPowerJac k z • ‖z ^ k - a‖⁻¹
  have h : Integrable g (volume.restrict 𝔻) := by
    rw [← dls_disk_restrict_ne,← dlsRootSector_union hk]
    exact integrableOn_iUnion_of_summable_integral_norm
      (fun i => (dlsPowerJac_sector i _).1.mp hi) Summable.of_finite
  have hm := dls_ball_measurePreserving dlsPlane.symm
  refine ⟨hm.integrable_comp_of_integrable h,?_⟩
  change (∫ x in 𝔹, g (dlsPlane.symm x)) ≤ _
  rw [hm.integral_comp dlsPlane.symm.toHomeomorph.measurableEmbedding]
  exact (dlsPowerJac_integral hk hi).trans_le (mul_le_mul_of_nonneg_left hle (by positivity))

theorem dlsEllipse_competitor (A : ℂ →L[ℝ] Y) (hk : 0 < k) (hc : ‖c‖ < 1) :
    ∃ D, HasDirichletEnergy 𝔹 (dlsPairRoot A (dlsEllipse k c)) D ∧
      D ≤ (2 * (k:ℝ) * volume.real 𝔻) *
        ((1+‖c‖^2)^2 * dlsPlaneDensity A / (1-‖c‖^2)) := by
  have hs := dlsEllipse_smooth k c
  let b := dlsRootBound A (dlsEllipse k c)
  have hm (j) : Measurable (b j) := by
    have h := (dlsRootBranch_measurable (0:Fin 2)).comp hs.continuous.measurable
    have hd := hs.continuous_fderiv (by simp)
    simp only [Function.comp_def] at h
    unfold b dlsRootBound
    fun_prop
  obtain ⟨hi,hle⟩ := reciprocal_pullback (show 0 < 2*k by omega) (dlsEllipseCenter c)
  have hI := hi.const_mul (dlsEllipseCoefficient A c)
  have hsq (j) : Integrable (fun x => b j x ^ 2) μ := by
    refine hI.mono' ((hm j).pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun i => b i x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (dlsEllipse_density_le A k hc x)
  have hb (j) : MemLp (b j) 2 μ :=
    (memLp_two_iff_integrable_sq (hm j).aestronglyMeasurable).mpr (hsq j)
  obtain ⟨D,hD,hd⟩ := dlsPairRoot_energy hs hb
  refine ⟨D,hD,hd.trans ?_⟩
  have hpos : 0 < 1-‖c‖^2 := by nlinarith [norm_nonneg c]
  have hnn : 0 ≤ dlsEllipseCoefficient A c := by
    unfold dlsEllipseCoefficient dlsPlaneDensity
    positivity
  refine (integral_mono (integrable_finsetSum _ (fun j _ => hsq j)) hI
    (dlsEllipse_density_le A k hc)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hle hnn).trans ?_
  unfold dlsEllipseCoefficient
  push_cast
  apply le_of_eq
  field_simp

end LeanGeometry.QValued
