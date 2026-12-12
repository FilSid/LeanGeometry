module

public import LeanGeometry.GMT.QValued.DLSBlowupTarget
public import LeanGeometry.GMT.QValued.DLSBlowupZoom

/-! # DLS (3.51), exact blow-up normalization and scaling laws -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)} {x c y : Source m} {r k s R : ℝ}
local notation "X" => Source m
local notation "μU" => volume.restrict (U : Set (Source m))

/-- The normalization in DLS (3.51), with a real exponent before division. -/
@[expose] def dlsBlowupScale (f : Source m → Sym (Source n) Q) (x : X) (r : ℝ) :=
  r ^ (((m:ℝ)-2)/2) / Real.sqrt (dlsBallEnergy f x r)

/-- The blow-up at x and scale r in (3.51). -/
@[expose] def dlsBlowup (f : Source m → Sym (Source n) Q) (x : X) (r : ℝ) (y : X) :=
  dilate (dlsBlowupScale f x r) (f (x + r • y))

theorem dlsBlowupScale_pos (hr : 0 < r) (hD : 0 < dlsBallEnergy f x r) :
    0 < dlsBlowupScale f x r :=
  div_pos (Real.rpow_pos_of_pos hr _) (Real.sqrt_pos.mpr hD)

theorem dlsBlowupScale_sq (hr : 0 < r) (hD : 0 < dlsBallEnergy f x r) :
    (dlsBlowupScale f x r)^2 = r^m / (r^2 * dlsBallEnergy f x r) := by
  unfold dlsBlowupScale
  rw [div_pow,Real.sq_sqrt hD.le,← Real.rpow_mul_natCast hr.le,
    Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_sub hr,
    Real.rpow_natCast,Real.rpow_two]
  field_simp

theorem dlsBlowup_center (hf : f x = Sym.replicate Q 0) (r : ℝ) :
    dlsBlowup f x r 0 = Sym.replicate Q 0 := by
  rw [dlsBlowup,smul_zero,add_zero,hf,dls_dilate_zero]

theorem dlsBlowup_mapsTo (hr : 0 < r) (x : X) (s : ℝ) :
    MapsTo (fun y : X => x + r • y) (ball 0 s) (ball x (r*s)) := by
  intro y hy
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_lt_mul_of_pos_left (by simpa only [mem_ball,dist_zero_right] using hy) hr

theorem dlsBlowup_continuousOn (hr : 0 < r) (hc : ContinuousOn f (ball x (r*s))) :
    ContinuousOn (dlsBlowup f x r) (ball 0 s) :=
  (dls_dilate_lipschitz _).continuous.comp_continuousOn
    (hc.comp (by fun_prop) (dlsBlowup_mapsTo hr _ _))

theorem dlsBlowup_minimizing (hr : 0 < r) (hD : 0 < dlsBallEnergy f x r)
    (hmin : IsDirMinimizing ⟨ball x (r*s),isOpen_ball⟩ f) :
    IsDirMinimizing ⟨ball (0:X) s,isOpen_ball⟩ (dlsBlowup f x r) :=
  (hmin.rescale hr).scaleTarget (dlsBlowupScale_pos hr hD)

theorem dlsBlowup_energy (hr : 0 < r) (hD : 0 < dlsBallEnergy f x r)
    (hf : MemMetricSobolev (ball x (r*s)) 2 f) :
    HasDirichletEnergy (ball (0:X) s) (dlsBlowup f x r)
      (dlsBallEnergy f x (r*s) / dlsBallEnergy f x r) := by
  have he := HasDirichletEnergy.scaleTarget (Ω := ⟨ball (0:X) s,isOpen_ball⟩)
    (hf.hasBallEnergy.rescale hr) (dlsBlowupScale_pos hr hD)
  rw [dlsBlowupScale_sq hr hD] at he
  have heq : r^m / (r^2 * dlsBallEnergy f x r) *
      ((r^m)⁻¹ * (r^2 * dlsBallEnergy f x (r*s))) =
      dlsBallEnergy f x (r*s) / dlsBallEnergy f x r := by field_simp
  rw [heq] at he
  exact he

theorem dlsBlowup_unit_energy (hr : 0 < r) (hD : 0 < dlsBallEnergy f x r)
    (hf : MemMetricSobolev (ball x r) 2 f) :
    HasDirichletEnergy (ball (0:X) 1) (dlsBlowup f x r) 1 := by
  have he := dlsBlowup_energy (s := 1) hr hD (by rwa [mul_one])
  rwa [mul_one,div_self hD.ne'] at he

theorem dlsBlowup_height [NeZero m] (hr : 0 < r) (hD : 0 < dlsBallEnergy f x r) (s : ℝ) :
    dlsHeight (dlsBlowup f x r) 0 s = dlsHeight f x (r*s) / (r * dlsBallEnergy f x r) := by
  have hh (θ : sphere (0:X) 1) :
      matchingDist (dlsBlowup f x r (0 + s • (θ:X))) (Sym.replicate Q 0) ^ 2 =
      (dlsBlowupScale f x r)^2 *
        matchingDist (f (x + (r*s) • (θ:X))) (Sym.replicate Q 0) ^ 2 := by
    rw [zero_add,dlsBlowup,smul_smul,dls_scale_probe (dlsBlowupScale_pos hr hD),
      dls_dilate_zero,mul_pow]
  unfold dlsHeight dlsSurfaceIntegral
  simp_rw [hh]
  rw [integral_const_mul,dlsBlowupScale_sq hr hD,mul_pow]
  have hm : r ^ m = r ^ (m-1) * r := by
    rw [← pow_succ,Nat.sub_add_cancel (NeZero.one_le : 1 ≤ m)]
  rw [hm]
  field_simp

theorem dlsBlowup_frequency [NeZero m] (hr : 0 < r) (hD : 0 < dlsBallEnergy f x r)
    (hf : MemMetricSobolev (ball x (r*s)) 2 f) :
    dlsFrequency (dlsBlowup f x r) 0 s = dlsFrequency f x (r*s) := by
  unfold dlsFrequency
  rw [(dlsBlowup_energy hr hD hf).dlsBallEnergy_eq,dlsBlowup_height hr hD]
  field_simp

end LeanGeometry.QValued
