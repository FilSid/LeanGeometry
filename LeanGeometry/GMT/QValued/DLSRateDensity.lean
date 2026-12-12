module

public import LeanGeometry.GMT.QValued.DLSRateVector
public import LeanGeometry.GMT.QValued.DLSBranchCone

/-! # Orthogonality of the radial and angular terms on a circle -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set
open TauCeti
open scoped Topology NNReal RealInnerProductSpace

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "μ" => volume.restrict 𝓘

private theorem period_pos : 0 < 𝓛 := by positivity
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝓡" => (Set.prod (Ioo (0:ℝ) 1) (Ioo 0 𝓛))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))

variable {n Q : ℕ} {a b : ℝ} {f u v : ℝ → Source n}

theorem DLSBallGradient.add {g h : ℂ → Source n} {D E : ℂ → ℂ →L[ℝ] Source n}
    (hg : DLSBallGradient g D) (hh : DLSBallGradient h E) :
    DLSBallGradient (g+h) (D+E) :=
  ⟨hg.1.add hh.1,fun v => (hg.2.1 v).add (hh.2.1 v),
    hasWeakFDerivOn_iff.mpr fun v =>
      (hg.2.2.hasWeakLineDerivOn v).add (hh.2.2.hasWeakLineDerivOn v)⟩

private theorem sq_split (a b : ℝ) (u v : Source n) :
    ‖a • u + b • v‖^2 = (a^2-a*b)*‖u‖^2 + (b^2-a*b)*‖v‖^2 + (a*b)*‖u+v‖^2 := by
  rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs]
  ring

theorem dlsLoopSq_ortho (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (he : dlsLoopSq (u+v) = dlsLoopSq u + dlsLoopSq v) (a b : ℝ) :
    dlsLoopSq (fun t => a • u t + b • v t) = a^2*dlsLoopSq u + b^2*dlsLoopSq v := by
  have h₁ := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have h₂ := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have h₃ := (memLp_two_iff_integrable_sq_norm (hu.add hv).aestronglyMeasurable).mp (hu.add hv)
  unfold dlsLoopSq at *
  simp only [Pi.add_apply] at h₃ he
  simp only [sq_split]
  have hi : Integrable (fun t => (a^2-a*b) * ‖u t‖^2 + (b^2-a*b) * ‖v t‖^2) μ :=
    (h₁.const_mul _).add (h₂.const_mul _)
  rw [integral_add hi (h₃.const_mul _),
    integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,he]
  ring

theorem dlsLoopSq_add_deriv (hu : AbsolutelyContinuousOnInterval u 0 𝓛)
    (hv : AbsolutelyContinuousOnInterval v 0 𝓛) :
    dlsLoopSq (deriv (u+v)) = dlsLoopSq (deriv u + deriv v) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hu.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
    ae_restrict_of_ae hv.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht h₁ h₂
  have ht' : t ∈ uIcc 0 𝓛 := uIcc_of_le period_pos.le ▸ ht
  rw [deriv_add (h₁ ht') (h₂ ht')]
  rfl

private theorem frame_pair (u : ℝ → Source n) (a : ℝ) {r t : ℝ}
    (hr : 0 < r) (ht : t ∈ Ioc 0 𝓛) :
    dlsBranchFrame a u ((r:ℂ) * dlsPhase t) (dlsPhase t) = (r^(a-1)*a) • u t ∧
    dlsBranchFrame a u ((r:ℂ) * dlsPhase t) (dlsTangent t) = r^(a-1) • deriv u t := by
  have ho : ⟪dlsTangent t,dlsPhase t⟫ = 0 := by
    rw [real_inner_comm,Complex.inner,dlsTangent,mul_assoc,Complex.mul_conj',dlsPhase_norm]
    simp
  have ho' : ⟪dlsPhase t,dlsTangent t⟫ = 0 := by rw [real_inner_comm,ho]
  simp only [dlsBranchFrame_apply,dlsAngle_phase hr ht,norm_mul,dlsPhase_norm,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,real_inner_self_eq_norm_sq,dlsTangent_norm,
    ho',ho,one_pow,one_smul,zero_smul,add_zero,zero_add,
    mul_smul,and_self]

theorem dls_pair_density (u v : ℝ → Source n) (a b : ℝ) {r t : ℝ}
    (hr : 0 < r) (ht : t ∈ Ioc 0 𝓛) :
    dlsPlaneDensity ((dlsBranchFrame a u + dlsBranchFrame b v) ((r:ℂ) * dlsPhase t)) =
      ‖(r^(a-1)*a) • u t + (r^(b-1)*b) • v t‖^2 +
      ‖r^(a-1) • deriv u t + r^(b-1) • deriv v t‖^2 := by
  let D := (dlsBranchFrame a u + dlsBranchFrame b v) ((r:ℂ) * dlsPhase t)
  have h := dlsPlaneDensity_mul D (dlsPhase t)
  change _ + ‖D (dlsTangent t)‖^2 = _ at h
  simpa only [D,Pi.add_apply,add_apply,(frame_pair u a hr ht).1,
    (frame_pair v b hr ht).1,(frame_pair u a hr ht).2,(frame_pair v b hr ht).2,
    dlsPhase_norm,one_pow,one_mul] using h.symm

end LeanGeometry.QValued
