module

public import LeanGeometry.GMT.QValued.DLSRateDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Dirichlet cost of the two-power extension on the disk -/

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

private theorem step_power {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r^(2*a-1) = r * (r^(a-1))^2 := by
  rw [show 2*a-1 = 1 + ((a-1)*2) by ring,Real.rpow_add hr,Real.rpow_one,
    Real.rpow_mul hr.le,Real.rpow_two]

private theorem sq_integrable (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (a b : ℝ) :
    Integrable (fun t => ‖a • u t + b • v t‖^2) μ := by
  have h : MemLp (fun t => a • u t + b • v t) 2 μ :=
    (hu.const_smul a).add (hv.const_smul b)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

private theorem angular (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hdu : MemLp (deriv u) 2 μ) (hdv : MemLp (deriv v) 2 μ)
    (he : dlsLoopSq (u+v) = dlsLoopSq u + dlsLoopSq v)
    (he' : dlsLoopSq (deriv u + deriv v) = dlsLoopSq (deriv u) + dlsLoopSq (deriv v))
    (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ t in 𝓘, r • dlsPlaneDensity
      ((dlsBranchFrame a u + dlsBranchFrame b v) ((r:ℂ)*dlsPhase t))) =
        r^(2*a-1) * (a^2 * dlsLoopSq u + dlsLoopSq (deriv u)) +
        r^(2*b-1) * (b^2 * dlsLoopSq v + dlsLoopSq (deriv v)) := by
  rw [integral_smul]
  have hh :
      (∫ t in 𝓘, dlsPlaneDensity
        ((dlsBranchFrame a u + dlsBranchFrame b v) ((r:ℂ)*dlsPhase t))) =
      dlsLoopSq (fun t => (r^(a-1)*a) • u t + (r^(b-1)*b) • v t) +
      dlsLoopSq (fun t => r^(a-1) • deriv u t + r^(b-1) • deriv v t) := by
    rw [dlsLoopSq,dlsLoopSq,← integral_add (sq_integrable hu hv _ _)
      (sq_integrable hdu hdv _ _),← restrict_Ioc_eq_restrict_Icc]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => dls_pair_density _ _ _ _ hr ht
  rw [hh,dlsLoopSq_ortho hu hv he,dlsLoopSq_ortho hdu hdv he',smul_eq_mul,
    step_power hr a,step_power hr b]
  ring

private theorem radial_cost (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun r : ℝ => r^(2*a-1) * c) (Ioo (0:ℝ) 1) ∧
      (∫ r in Ioo (0:ℝ) 1, r^(2*a-1) * c) = c/(2*a) := by
  have ha' : -1 < 2*a-1 := by linarith
  have hi : IntervalIntegrable (fun r : ℝ => r^(2*a-1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' ha'
  constructor
  · exact (hi.1.mono_set Ioo_subset_Ioc_self).mul_const _
  rw [integral_mul_const,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (.inl ha'),sub_add_cancel,Real.one_rpow,
    Real.zero_rpow (by positivity : 2*a ≠ 0)]
  ring

theorem dls_pair_power_energy (ha : 0 < a) (hb : 0 < b)
    (hu : AbsolutelyContinuousOnInterval u 0 𝓛) (hpu : u 𝓛 = u 0)
    (hdu : MemLp (deriv u) 2 μ)
    (hv : AbsolutelyContinuousOnInterval v 0 𝓛) (hpv : v 𝓛 = v 0)
    (hdv : MemLp (deriv v) 2 μ)
    (he : dlsLoopSq (u+v) = dlsLoopSq u + dlsLoopSq v)
    (he' : dlsLoopSq (deriv (u+v)) = dlsLoopSq (deriv u) + dlsLoopSq (deriv v)) :
    (∫ z in 𝔻, dlsPlaneDensity ((dlsBranchFrame a u + dlsBranchFrame b v) z)) =
      (a^2 * dlsLoopSq u + dlsLoopSq (deriv u))/(2*a) +
      (b^2 * dlsLoopSq v + dlsLoopSq (deriv v))/(2*b) := by
  have h := (dlsBranch_gradient ha hu hpu hdu).add (dlsBranch_gradient hb hv hpv hdv)
  have hi := (dls_polar_disk _).1.mp h.integrable_density
  rw [(dls_polar_disk _).2,dls_polar_measure,integral_prod _ (by
    rw [← dls_polar_measure]; exact hi)]
  rw [← (radial_cost ha _).2,← (radial_cost hb _).2,
    ← integral_add (radial_cost ha _).1 (radial_cost hb _).1]
  rw [dlsLoopSq_add_deriv hu hv] at he'
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact angular (dls_loop_memLp hu) (dls_loop_memLp hv) hdu hdv he he' a b hr.1

end LeanGeometry.QValued
