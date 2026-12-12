module

public import LeanGeometry.GMT.QValued.DLSBranchMonomial
public import LeanGeometry.GMT.QValued.DLSBlowup
import LeanGeometry.GMT.QValued.DLSComplexSlicingEnergy

/-! # Recovering the angular Sobolev data of a planar homogeneous map

Use a single good radius strictly inside the disk. In particular, the
input map need only be continuous in the open disk.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
variable {n Q K L : ℕ} {α : ℝ} {f : ℝ → Sym (Source n) Q}
    {g : ℝ → Sym (Source n) K} {h : ℝ → Sym (Source n) L}
    {γ : ℝ → Source n}

theorem IsCircleSobolev.dilate_values (hf : IsCircleSobolev 2 f) (c : ℝ) :
    IsCircleSobolev 2 (fun t => dilate c (f t)) := by
  obtain ⟨u,hu,V,hV,hD,hb⟩ := hf.selection
  have hs : IsCircleSelection 2 (fun t => dilate c (f t)) (fun t i => c • u t i) := by
    refine ⟨fun t ht => ?_,_,hV.const_mul ‖c‖,?_,fun x hx y hy hxy i => ?_⟩
    · change _ = Multiset.map (c • ·) (f t).val
      rw [← hu t ht,Multiset.map_coe,← List.ofFn_comp']
    · refine (hD.const_mul ‖c‖).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hV.ae_differentiableAt]
        with t ht hd
      exact (deriv_const_mul ‖c‖ (hd (uIcc_of_le (by positivity : 0 ≤ 𝓛) ▸ ht))).symm
    · rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,← mul_sub]
      exact mul_le_mul_of_nonneg_left (hb x hx y hy hxy i) (norm_nonneg _)
  exact hs.sobolev hf.1 (congrArg (dilate c) hf.2.2.1)

variable [NeZero n] [NeZero Q] {F : Source 2 → Sym (Source n) Q}

/-- Existence of an interior circle on which the given continuous representative
is already Sobolev, with no redefinition at exceptional angles. -/
theorem dls_continuous_circle (hF : MemMetricSobolev 𝔹 2 F) (hc : ContinuousOn F 𝔹) :
    ∃ r ∈ Ioo (0:ℝ) 1, IsCircleSobolev 2 (F ∘ dlsCirclePoint 0 r) := by
  obtain ⟨N,C,ξ,hC,hi,hξ,hinv,hloc,hE⟩ := dls_white_energy_embedding Q n
  obtain ⟨G,hG,_⟩ := hE 2 𝒟 isBounded_ball _ hF
  have : NeZero (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp [Measure.restrict_eq_zero]⟩
  obtain ⟨r,hr,h,ha,hp,hd,he⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    hG.circle_restriction).exists
  have hL : 0 < 𝓛 := by positivity
  have hh := ha.continuousOn
  rw [uIcc_of_le hL.le] at hh
  have hr' : ContinuousOn (F ∘ dlsCirclePoint 0 r) 𝓘 := by
    refine hc.comp (f := dlsCirclePoint 0 r) ?_ ?_
    · have hu := dlsUnitCircle_lipschitz.continuous
      unfold dlsCirclePoint
      fun_prop
    exact fun t _ => mem_ball.mpr ((dlsCirclePoint_dist 0 hr.1.le t).trans_lt hr.2)
  have he' := eqOn_Icc_of_continuousOn_ae_eq hL
    (hξ.continuous.comp_continuousOn hr') hh (he.mono fun _ hv => hv.1.symm)
  exact ⟨r,hr,(dls_hasCircleEnergy_of_white hC hi hinv hloc ha hp hd he').1⟩

omit [NeZero n] [NeZero Q] in
/-- The angular data from any good radius generates the same cone, including
at the center. -/
theorem IsDLSHomogeneous.angular_cone (hh : IsDLSHomogeneous F 0 1 α)
    (hα : 0 < α) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    EqOn F (dlsAngularCone α (fun t => dilate (r ^ α)⁻¹ (F (dlsCirclePoint 0 r t)))) 𝔹 := by
  intro x hx
  by_cases he : x = 0
  · subst x
    apply Subtype.ext
    rw [hh.center zero_lt_one hα,Sym.val_replicate]
    change _ = Multiset.map ((‖(0:Source 2)‖ ^ α) • ·) _
    simp [Real.zero_rpow hα.ne',Multiset.map_const']
  let t := dlsAngle (dlsPlane.symm x)
  have hpolar : ‖x‖ • dlsUnitCircle t = x := by
    change ‖x‖ • dlsPlane (dlsPhase t) = x
    have h := dlsPhase_dlsAngle (dlsPlane.symm x)
    rw [dlsPlane.symm.norm_map] at h
    rw [← dlsPlane.map_smul,Complex.real_smul,h,dlsPlane.apply_symm_apply]
  have hx' : ‖x‖ ∈ Ioo (0:ℝ) 1 :=
    ⟨norm_pos_iff.mpr he,by simpa only [mem_ball,dist_zero_right] using hx⟩
  have hp := hh.ray hr hx' (dlsUnitDirection t)
  change F (0 + ‖x‖ • dlsUnitCircle t) = _ at hp
  rw [zero_add,hpolar,Real.div_rpow hx'.1.le hr.1.le,div_eq_mul_inv] at hp
  rw [dlsAngularCone,dilate_mul]
  exact hp

/-- Reduction of continuous Dir-minimizing homogeneous maps on the disk to
Dir-minimizing cones of angular Sobolev loops. -/
theorem IsDLSHomogeneous.exists_cone (hh : IsDLSHomogeneous F 0 1 α)
    (hα : 0 < α) (hc : ContinuousOn F 𝔹) (hm : IsDirMinimizing 𝒟 F) :
    ∃ f : ℝ → Sym (Source n) Q, IsCircleSobolev 2 f ∧
      EqOn F (dlsAngularCone α f) 𝔹 ∧ IsDirMinimizing 𝒟 (dlsAngularCone α f) := by
  obtain ⟨r,hr,hf⟩ := dls_continuous_circle hm.choose_spec.1.1 hc
  have he := hh.angular_cone hα hr
  exact ⟨_,hf.dilate_values (r ^ α)⁻¹,he,hm.congr_ae
    ((ae_restrict_mem measurableSet_ball).mono fun _ ht => he ht)⟩

end LeanGeometry.QValued
