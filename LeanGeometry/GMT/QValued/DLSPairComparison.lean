module

public import LeanGeometry.GMT.QValued.DLSPairCompetitor
public import LeanGeometry.GMT.QValued.DLSBranchDisjoint
import LeanGeometry.GMT.QValued.DLSBranchJoin
import LeanGeometry.GMT.QValued.DLSRollPower
import LeanGeometry.GMT.QValued.DLSContinuousBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # Comparing a centered integral-degree pair to elliptic competitors -/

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
local notation "𝔻" => ball (0:ℂ) 1


variable [NeZero n]

private theorem monomial_energy (A : ℂ →L[ℝ] Y) (hk : 0 < k) :
    HasDirichletEnergy 𝔹 (dlsMonomial 1 k A) (k * volume.real 𝔻 * dlsPlaneDensity A) := by
  have hA : DLSBallGradient A (fun _ => A) := by
    have : IsFiniteMeasure (volume.restrict 𝔻) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    refine ⟨(memLp_two_iff_integrable_sq_norm A.continuous.aestronglyMeasurable).mpr ?_,
      fun v => memLp_const (A v),?_⟩
    · exact ((A.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
    · have hl : LocallyLipschitzOn 𝔻 A := fun _ _ =>
        ⟨_,univ,univ_mem,A.lipschitzWith.lipschitzOnWith⟩
      have hw := hl.hasWeakFDerivOn_fderiv (Ω := dlsUnitBall ℂ) (μ := volume)
      rwa [show fderiv ℝ A = fun _ => A from funext fun _ => A.hasFDerivAt.fderiv] at hw
  obtain ⟨D,hD,he⟩ := hA.power hk A.continuous.continuousOn
  have hh := dls_lemma_3_12_interior (Q:=1) (by decide) hD
  rw [he,setIntegral_const,smul_eq_mul,← mul_assoc] at hh
  exact hh

omit [NeZero n] in
private theorem pair_eq (k : ℕ) (A : ℂ →L[ℝ] Y) :
    (fun x => dlsJoin rfl (dlsMonomial 1 k A x) (dlsMonomial 1 k (-A) x)) =
      fun x => dlsOpposite (A (dlsPlane.symm x ^ k)) := by
  funext x
  rw [dlsMonomial_one,dlsMonomial_one]
  rfl

theorem dlsPair_comparison (A : ℂ →L[ℝ] Y) (hk : 0 < k)
    (hm : IsDirMinimizing 𝒟 (fun x => dlsJoin rfl (dlsMonomial 1 k A x)
      (dlsMonomial 1 k (-A) x))) (c : ℂ) (hc : ‖c‖ < 1) :
    dlsPlaneDensity A ≤ (1+‖c‖^2)^2 * dlsPlaneDensity (dlsUnstretch A c) / (1-‖c‖^2) := by
  have hE := (monomial_energy A hk).join (Ω:=𝒟) (monomial_energy (-A) hk) isBounded_ball rfl
  have he : dlsPlaneDensity (-A) = dlsPlaneDensity A := by simp [dlsPlaneDensity]
  rw [he,← two_mul ((k:ℝ)*_ * dlsPlaneDensity A),← mul_assoc,← mul_assoc,pair_eq] at hE
  rw [pair_eq] at hm
  obtain ⟨e,he,hmin⟩ := hm
  obtain ⟨D,hD,hb⟩ := dlsEllipse_competitor (dlsUnstretch A c) hk hc
  have ho : Continuous (dlsOpposite (n:=n)) :=
    (LipschitzWith.of_dist_le_mul (K:=⟨Real.sqrt 2,by positivity⟩) dlsOpposite_dist).continuous
  have ht := sameSobolevTrace_of_continuousOn_closure (Ω:=𝒟) isBounded_ball hD.1 he.1
    (dlsPairRoot_continuous _ (dlsEllipse_smooth k c)).continuousOn
    (show Continuous (fun x => dlsOpposite (A (dlsPlane.symm x ^ k))) by fun_prop).continuousOn
    .rfl .rfl
  have h := hmin _ _ hD (ht (by
    intro x hx
    change x ∈ frontier 𝔹 at hx
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hx
    rw [dlsPairRoot_eq _ (dlsEllipse_boundary k c x hx),dlsUnstretch_cancel hc]))
  rw [he.unique hE] at h
  have hp : 0 < volume.real 𝔻 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  exact le_of_mul_le_mul_left (h.trans hb) (by positivity)

end LeanGeometry.QValued
