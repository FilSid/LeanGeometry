module

public import LeanGeometry.GMT.QValued.DLSComplexRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Homogeneous extensions of continuous angular profiles

The factor r^(β-1) in the gradient is square-integrable against the
planar Jacobian for every β > 0, including fractional exponents.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TauCeti
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝓡" => (Set.prod (Ioo (0:ℝ) 1) (Ioo 0 𝓛))
variable {n : ℕ} {h : ℝ → Source n} {β : ℝ}

/-- Homogeneous extension of a loop lifted to a single sheet. -/
@[expose] def dlsBranch (β : ℝ) (h : ℝ → Source n) (z : ℂ) :=
  ‖z‖ ^ β • h (dlsAngle z)

/-- The formal partial derivatives in the orthonormal radial frame. -/
@[expose] def dlsBranchFrame (β : ℝ) (h : ℝ → Source n) (z : ℂ) : ℂ →L[ℝ] Source n :=
  ‖z‖ ^ (β-1) • ((innerSL ℝ (dlsPhase (dlsAngle z))).smulRight (β • h (dlsAngle z)) +
    (innerSL ℝ (dlsTangent (dlsAngle z))).smulRight (deriv h (dlsAngle z)))

theorem dlsBranchFrame_apply (β : ℝ) (h : ℝ → Source n) (z v : ℂ) :
    dlsBranchFrame β h z v = ‖z‖ ^ (β-1) •
      (⟪dlsPhase (dlsAngle z),v⟫ • (β • h (dlsAngle z)) +
       ⟪dlsTangent (dlsAngle z),v⟫ • deriv h (dlsAngle z)) := rfl

theorem dlsBranch_zero (hβ : 0 < β) : dlsBranch β h 0 = 0 := by
  simp [dlsBranch,Real.zero_rpow hβ.ne']

theorem dlsBranch_phase {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioc 0 𝓛) :
    dlsBranch β h ((r:ℂ) * dlsPhase t) = r ^ β • h t := by
  rw [dlsBranch,dlsAngle_phase hr ht,norm_mul,dlsPhase_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr]

theorem dlsBranch_smul (hβ : 0 < β) (z : ℂ) (t : ℝ) (ht : 0 < t) :
    dlsBranch β h (t • z) = t ^ β • dlsBranch β h z := by
  by_cases hz : z = 0
  · simp [hz,dlsBranch_zero hβ]
  have hp := norm_pos_iff.mpr hz
  have he : t • z = ((t * ‖z‖ : ℝ):ℂ) * dlsPhase (dlsAngle z) := by
    rw [Complex.real_smul,Complex.ofReal_mul,mul_assoc,dlsPhase_dlsAngle]
  rw [he,dlsBranch_phase (mul_pos ht hp) (dlsAngle_mem _),Real.mul_rpow ht.le hp.le,
    mul_smul]
  rfl

theorem dlsBranch_polar (hβ : 0 < β) (hp : h 𝓛 = h 0) {r t : ℝ}
    (hr : 0 ≤ r) (ht : t ∈ 𝓘) :
    dlsBranch β h ((r:ℂ) * dlsPhase t) = r ^ β • h t := by
  rcases hr.eq_or_lt with hr|hr
  · subst r
    simp [dlsBranch_zero hβ,Real.zero_rpow hβ.ne']
  rcases ht.1.eq_or_lt with h0|h0
  · subst t
    have he := dlsBranch_phase (β:=β) (h:=h) hr (show 𝓛 ∈ Ioc 0 𝓛 from ⟨by positivity,le_rfl⟩)
    rwa [dlsPhase_period,hp,← dlsPhase_zero] at he
  exact dlsBranch_phase hr ⟨h0,ht.2⟩

/-- The cut along the positive real axis is removable by the endpoint
condition and the center is removable by positivity of the exponent. -/
theorem dlsBranch_continuous (hβ : 0 < β) (hp : h 𝓛 = h 0) (hc : ContinuousOn h 𝓘) :
    ContinuousOn (dlsBranch β h) (closedBall 0 1) := by
  let p : (Icc (0:ℝ) 1) × 𝓘 → closedBall (0:ℂ) 1 := fun q =>
    ⟨((q.1.val:ℝ):ℂ) * dlsPhase q.2,by
      rw [mem_closedBall,dist_zero_right,norm_mul,dlsPhase_norm,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg q.1.2.1]
      exact q.1.2.2⟩
  have hs : Function.Surjective p := by
    rintro ⟨z,hz⟩
    rw [mem_closedBall,dist_zero_right] at hz
    exact ⟨(⟨‖z‖,norm_nonneg _,hz⟩,⟨dlsAngle z,Ioc_subset_Icc_self (dlsAngle_mem z)⟩),
      Subtype.ext (dlsPhase_dlsAngle z)⟩
  have hp' : Continuous p := by
    have := dlsPhase_smooth.continuous
    unfold p
    fun_prop
  rw [continuousOn_iff_continuous_domRestrict,
    (hp'.isClosedMap.isQuotientMap hp' hs).continuous_iff]
  have h₁ : Continuous (fun q : (Icc (0:ℝ) 1) × 𝓘 => (q.1.val:ℝ) ^ β) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const (fun _ => Or.inr hβ.le)
  have h₂ := (continuousOn_iff_continuous_domRestrict.mp hc).comp
    (continuous_snd (X:=↥(Icc (0:ℝ) 1)))
  exact (h₁.smul h₂).congr fun q => (dlsBranch_polar hβ hp q.1.2.1 q.2.2).symm

private theorem weighted_memLp {k : ℝ → Source n} (hk : MemLp k 2 (volume.restrict 𝓘))
    {a : ℝ} (ha : -1 < a) :
    MemLp (fun z : ℂ => ‖z‖ ^ a • k (dlsAngle z)) 2 (volume.restrict 𝔻) := by
  have hm : AEStronglyMeasurable (fun z : ℂ => ‖z‖ ^ a) (volume.restrict 𝔻) :=
    (show Measurable (fun z : ℂ => ‖z‖ ^ a) by fun_prop).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm
    (hm.smul (dlsAngle_memLp hk).aestronglyMeasurable)).mpr
  apply (dls_polar_disk _).1.mpr
  have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ (a * 2 + 1) * ‖k p.2‖^2) 𝓡 := by
    unfold IntegrableOn
    rw [dls_polar_measure]
    have hr : IntegrableOn (fun r : ℝ => r ^ (a*2+1)) (Icc 0 1) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
    exact hr.mul_prod ((memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk)
  refine hi.congr_fun ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p hp
  have h₀ := hp.1.1
  change p.1 ^ (a * 2 + 1) * ‖k p.2‖^2 =
    p.1 • ‖‖(p.1:ℂ) * dlsPhase p.2‖ ^ a • k (dlsAngle ((p.1:ℂ) * dlsPhase p.2))‖ ^ 2
  simp only [dlsAngle_phase h₀ (Ioo_subset_Ioc_self hp.2),
    norm_smul,norm_mul,dlsPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₀,
    abs_of_nonneg (Real.rpow_nonneg h₀.le _),smul_eq_mul]
  rw [Real.rpow_add_one h₀.ne',Real.rpow_mul h₀.le,Real.rpow_two]
  ring

theorem dlsBranchFrame_memLp (hβ : 0 < β) (hh : MemLp h 2 (volume.restrict 𝓘))
    (hd : MemLp (deriv h) 2 (volume.restrict 𝓘)) (v : ℂ) :
    MemLp (fun z => dlsBranchFrame β h z v) 2 (volume.restrict 𝔻) := by
  have htop (e : ℝ → ℂ) (hc : Continuous e) (he : ∀ t, ‖e t‖ = 1) :
      MemLp (fun t => ⟪e t,v⟫) ⊤ (volume.restrict 𝓘) :=
    memLp_top_of_bound (hc.inner continuous_const).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun t => by simpa [he] using norm_inner_le_norm (𝕜 := ℝ) (e t) v)
  have hp := htop _ dlsPhase_smooth.continuous dlsPhase_norm
  have ht := htop _ (continuous_const.mul dlsPhase_smooth.continuous) dlsTangent_norm
  exact weighted_memLp ((hp.smul (hh.const_smul β)).add (ht.smul hd)) (a:=β-1) (by linarith)

theorem dlsBranch_memLp (hβ : 0 < β) (hh : MemLp h 2 (volume.restrict 𝓘)) :
    MemLp (dlsBranch β h) 2 (volume.restrict 𝔻) :=
  weighted_memLp hh (a:=β) (by linarith)

end LeanGeometry.QValued
