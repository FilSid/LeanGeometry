module

public import LeanGeometry.GMT.QValued.DLSBlowupLower
public import LeanGeometry.GMT.QValued.DLSFrequencyExamples
import LeanGeometry.GMT.QValued.DLSComplexColumns
import LeanGeometry.GMT.QValued.DLSHarmonicCounterexample
import LeanGeometry.GMT.QValued.LipschitzSobolev

/-! # The center condition in DLS Proposition 5.2

The translated identity has positive energy but frequency limit zero at
the origin. Thus (5.6) cannot have a strictly positive limiting energy
without a condition at the center.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology InnerProductSpace
open scoped Topology ENNReal
attribute [local instance] matchingMetric
local notation "X" => Source 2
local notation "𝔹" => (ball (0:X) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
local notation "A" => volume.real 𝔹
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

private theorem area_pos : 0 < A :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

private theorem translation (p : X) :
    IsDirMinimizing 𝒟 (fun y => dlsPlaneId (y+p)) := by
  let f (y : X) := dlsPlaneId (y+p)
  have hf := (memMetricSobolev_of_lipschitz 𝔹 isOpen_ball isBounded_ball
    (u := f) (K := 1) (fun y z => by simp [f,dlsPlaneId,matchingDist_one_replicate])
    2 (by norm_num)).1
  have h := IsDLSLipschitzDomain.ball (n := 1) (0:X) 1
  obtain ⟨w,hw⟩ := dls_one_lift_exists h isBounded_ball hf
  refine (hw.harmonic_iff h isBounded_ball).mpr ⟨fun y => y+p,?_,?_⟩
  · intro x _
    refine ⟨by fun_prop,Eventually.of_forall fun y => ?_⟩
    have hd : fderiv ℝ (fun z : X => z+p) = fun _ => ContinuousLinearMap.id ℝ X :=
      funext fun z => ((hasFDerivAt_id z).add_const p).fderiv
    simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_two_apply,hd]
  · filter_upwards with y
    exact dls_singleton_value _

private theorem translation_energy (p : X) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    dlsBallEnergy (fun y => dlsPlaneId (y+p)) 0 r = 2 * r^2 * A := by
  have hd (y : X) : HasApproxQFDerivAt (fun y => dlsPlaneId (y+p)) (fun _ => y+p)
      (fun _ => ContinuousLinearMap.id ℝ X) y := by
    apply HasQFDerivAt.approx
    refine hasQFDerivAt_iff_selection.mpr ⟨fun _ _ _ => rfl,fun z _ => z+p,?_,
      rfl,fun _ => (hasFDerivAt_id _).add_const p⟩
    intro z
    apply Subtype.ext
    simp [dlsPlaneId,unorderedTuple,Sym.replicate]
  rw [dls_ball_energy_eq (translation p).sobolev (Eventually.of_forall hd) (ball_subset_ball hr.2),
    ← dlsPlaneId_energy hr.1,dls_ball_energy_eq (dlsPlaneId_minimizing 1).sobolev
      (Eventually.of_forall dlsPlaneId_derivative) (ball_subset_ball hr.2)]

/-- Counterexample to the strictly positive D₀ in (5.6), including the
frequency limit and the failure even on an arbitrarily small interval. -/
theorem dls_proposition_5_2_counterexample :
    ∃ f : X → Sym X 1, Continuous f ∧ IsDirMinimizing 𝒟 f ∧ f 0 ≠ Sym.replicate 1 0 ∧
      0 < dlsBallEnergy f 0 1 ∧ Tendsto (dlsFrequency f 0) 𝓝₊ (𝓝 0) ∧
      ∀ D₀ : ℝ, 0 < D₀ → ¬ ∀ᶠ r in 𝓝₊,
        0 ≤ dlsBallEnergy f 0 r / r ^ (2 * (0:ℝ)) - D₀ := by
  let p : X := EuclideanSpace.single 0 1
  let f (y : X) := dlsPlaneId (y+p)
  have hp : ‖p‖ = 1 := by simp [p]
  have hc : Isometry f :=
    Isometry.of_dist_eq fun x y => (matchingDist_one_replicate _ _).trans (dist_add_right _ _ _)
  have h₀ : matchingDist (f 0) (Sym.replicate 1 0) = 1 := by
    simp [f,dlsPlaneId,matchingDist_one_replicate,hp]
  have ht : 𝓝₊ ≤ 𝓝[Icc (0:ℝ) 1] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self)
  have hD : Tendsto (dlsBallEnergy f 0) 𝓝₊ (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => 2 * r^2 * A) 𝓝₊ (𝓝 0) := by
      have hₜ : Tendsto (fun r : ℝ => r) 𝓝₊ (𝓝 0) := nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds (x:=(2:ℝ))).mul (hₜ.pow 2)).mul
          (tendsto_const_nhds (x:=A))
    have hm : ∀ᶠ r in 𝓝₊, r ∈ Icc (0:ℝ) 1 := ht self_mem_nhdsWithin
    exact h.congr' (hm.mono fun r hr => (translation_energy p hr).symm)
  refine ⟨f,hc.continuous,translation p,?_,?_,?_,?_⟩
  · intro he
    rw [he,matchingDist_self] at h₀
    exact zero_ne_one h₀
  · rw [show dlsBallEnergy f 0 1 = _ from translation_energy p (right_mem_Icc.mpr zero_le_one)]
    simpa using area_pos
  · have hh : Tendsto (dlsSphereMeanSq f 0) 𝓝₊ (𝓝 (dlsSphereMeanSq f 0 0)) :=
      (dlsSphereMeanSq_continuous hc.continuous.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left ht
    have hs : 0 < dlsSphereMeanSq f 0 0 := by
      simp [dlsSphereMeanSq,h₀,Measure.toSphere_real_apply_univ,Source]
      exact area_pos
    have h := hD.div hh hs.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change dlsBallEnergy f 0 r / dlsSphereMeanSq f 0 r =
      r * dlsBallEnergy f 0 r / (r^(2-1:ℕ) * dlsSphereMeanSq f 0 r)
    rw [show 2-1 = (1:ℕ) by decide,pow_one,mul_div_mul_left _ _ (ne_of_gt hr)]
  · intro D₀ hpos he
    obtain ⟨r,hr,h⟩ := (he.and (hD.eventually (gt_mem_nhds hpos))).exists
    simp only [mul_zero,Real.rpow_zero,div_one,sub_nonneg] at hr
    exact h.not_ge hr

end LeanGeometry.QValued
