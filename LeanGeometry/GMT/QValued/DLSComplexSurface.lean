module

public import LeanGeometry.GMT.QValued.DLSComplexPlanarBall
public import LeanGeometry.GMT.QValued.DLSPolar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Arclength and angular measure in dimension two

The normalization of the angular measure in the radial disintegration
of Lebesgue measure is exactly dθ. Angular null sets yield null sets on
the boundary in the Hausdorff measure used to define Sobolev traces.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "X" => (Source 2)
local notation "S" => (sphere (0:X) 1)
local notation "𝔹" => (ball (0:X) 1)
local notation "σ" => (Measure.toSphere (volume : Measure X))

theorem dlsUnitCircle_norm (t : ℝ) : ‖dlsUnitCircle t‖ = 1 :=
  (dlsPlane.norm_map _).trans (dlsPhase_norm t)

theorem dlsUnitCircle_lipschitz : LipschitzWith 1 dlsUnitCircle := by
  have hp : LipschitzWith 1 dlsPhase := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (dlsPhase_deriv x).differentiableAt)
    intro x
    rw [(dlsPhase_deriv x).deriv]
    exact_mod_cast (dlsTangent_norm x).le
  have he := dlsPlane.isometry.lipschitzWith.comp hp
  rw [one_mul] at he
  exact he

/-- Arclength parametrization with values in the unit sphere subtype. -/
@[expose] def dlsUnitDirection (t : ℝ) : S :=
  ⟨dlsUnitCircle t,by rw [mem_sphere,dist_zero_right,dlsUnitCircle_norm]⟩

private theorem angular_integral {g : X → ℝ}
    (hg : IntegrableOn (fun x => g (‖x‖⁻¹ • x)) 𝔹) :
    (∫ t in 𝓘, g (dlsUnitCircle t)) = ∫ θ : S, g (θ:X) ∂σ := by
  have hi := dls_integral_ball_spheres hg
  have he : (∫ x in 𝔹, g (‖x‖⁻¹ • x)) = (1/2) * ∫ t in 𝓘, g (dlsUnitCircle t) := by
    rw [← (dls_ball_measurePreserving dlsPlane).integral_comp
      dlsPlane.toHomeomorph.measurableEmbedding]
    refine Eq.trans ?_ (dlsAngle_integral (fun t => g (dlsUnitCircle t)))
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by simp [ae_iff])] with z hz
    have he' := dlsPhase_dlsAngle z
    rw [← Complex.real_smul] at he'
    have h : ‖z‖⁻¹ • z = dlsPhase (dlsAngle z) := by
      calc
        _ = ‖z‖⁻¹ • (‖z‖ • dlsPhase (dlsAngle z)) := congrArg (‖z‖⁻¹ • ·) he'.symm
        _ = _ := inv_smul_smul₀ (norm_ne_zero_iff.mpr hz) _
    rw [dlsPlane.norm_map, ← dlsPlane.map_smul,h]
    rfl
  have hj : (∫ x in 𝔹, g (‖x‖⁻¹ • x)) = (1/2) * ∫ θ : S, g (θ:X) ∂σ := by
    rw [hi]
    trans ∫ r in Ioo (0:ℝ) 1, r * ∫ θ : S, g (θ:X) ∂σ
    · refine setIntegral_congr_fun measurableSet_Ioo ?_
      intro r hr
      simp only [dlsSurfaceIntegral,Nat.reduceSub,pow_one,zero_add,norm_smul,
        norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,abs_of_pos hr.1,inv_smul_smul₀ hr.1.ne']
    rw [integral_mul_const,restrict_Ioo_eq_restrict_Icc,← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  exact (mul_left_cancel₀ (by norm_num : (1/2:ℝ) ≠ 0) (he.symm.trans hj))

/-- Angular Lebesgue measure is the exact surface measure of the unit circle. -/
theorem dlsUnitDirection_measurePreserving :
    MeasurePreserving dlsUnitDirection (volume.restrict 𝓘) σ := by
  have hm : Measurable dlsUnitDirection :=
    (dlsUnitCircle_lipschitz.continuous.subtype_mk _).measurable
  refine ⟨hm,?_⟩
  apply (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe hm]
  ext s hs
  have hi : IntegrableOn (fun x : X => s.indicator (fun _ => (1:ℝ)) (‖x‖⁻¹ • x)) 𝔹 := by
    have hw : Measurable (fun x : X => ‖x‖⁻¹ • x) := by fun_prop
    exact (integrableOn_const (measure_ball_lt_top.ne : volume 𝔹 ≠ ⊤) (C := (1:ℝ))).indicator (hw hs)
  have he := angular_integral (g := s.indicator (fun _ => (1:ℝ))) hi
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  rw [← measureReal_def,← measureReal_def,← integral_indicator_one hs,← integral_indicator_one hs,
    integral_map (measurable_subtype_coe.comp hm).aemeasurable
      ((measurable_one.indicator hs).aestronglyMeasurable),
    integral_map measurable_subtype_coe.aemeasurable
      ((measurable_one.indicator hs).aestronglyMeasurable)]
  exact he


variable {R r : ℝ} {c : X}

/-- The positively oriented parametrization of the circle with center c and radius r. -/
@[expose] def dlsCirclePoint (c : X) (r t : ℝ) := c + r • dlsUnitCircle t

theorem dlsCirclePoint_dist (c : X) (hr : 0 ≤ r) (t : ℝ) :
    dist (dlsCirclePoint c r t) c = r := dls_dist_polar c hr (dlsUnitDirection t)

theorem dls_ae_angles {P : X → Prop} (hp : ∀ᵐ y ∂volume.restrict (ball c R), P y) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ᵐ t ∂volume.restrict 𝓘, P (dlsCirclePoint c r t) :=
  (dls_ae_spheres hp).mono fun _ h => dlsUnitDirection_measurePreserving.quasiMeasurePreserving.ae h

theorem dls_surface_integral_angles {g : X → ℝ}
    (hg : Integrable (fun θ : S => g (c + r • (θ:X))) σ) :
    IntegrableOn (g ∘ dlsCirclePoint c r) 𝓘 ∧
    dlsSurfaceIntegral c r g = r * ∫ t in 𝓘, g (dlsCirclePoint c r t) := by
  have hp := dlsUnitDirection_measurePreserving
  refine ⟨hp.integrable_comp_of_integrable hg,?_⟩
  rw [dlsSurfaceIntegral,show (2:ℕ)-1 = 1 from rfl,pow_one,← hp.map_eq,
    integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hg.aestronglyMeasurable)]
  rfl

theorem dls_integrable_angles {g : X → ℝ} (hg : IntegrableOn g (ball c R)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), IntegrableOn (g ∘ dlsCirclePoint c r) 𝓘 ∧
      dlsSurfaceIntegral c r g = r * ∫ t in 𝓘, g (dlsCirclePoint c r t) :=
  (dls_integrable_spheres hg).1.mono fun _ h => dls_surface_integral_angles h

theorem dls_ae_boundary_of_angles (c : X) (hr : 0 < r) {P : X → Prop}
    (hp : ∀ᵐ t ∂volume.restrict 𝓘, P (dlsCirclePoint c r t)) :
    ∀ᵐ x ∂dlsBoundaryMeasure ⟨ball c r,isOpen_ball⟩, P x := by
  let A := {t | ¬ P (dlsCirclePoint c r t)} ∩ 𝓘
  have ha : μH[1] A = 0 := by
    rw [hausdorffMeasure_real]
    rwa [ae_iff,Measure.restrict_apply' measurableSet_Icc] at hp
  have hl : LipschitzWith ⟨r,hr.le⟩ (dlsCirclePoint c r) := by
    have h := (dlsZoom_symm_lipschitz c hr).comp dlsUnitCircle_lipschitz
    simp only [Function.comp_def,dlsZoom_symm] at h
    refine h.weaken ?_
    change r * (1:ℝ) ≤ r
    rw [mul_one]
  have h := hl.hausdorffMeasure_image_le (d:=1) zero_le_one A
  rw [ha,mul_zero] at h
  change ∀ᵐ x ∂(μH[(2:ℕ)-(1:ℝ)]).restrict (frontier (ball c r)), P x
  rw [ae_iff,Measure.restrict_apply' isClosed_frontier.measurableSet,
    show ((2:ℕ):ℝ) - 1 = 1 by norm_num]
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp h)
  intro x hx
  have he : dlsZoom c hr x ∈ frontier 𝔹 := by
    change x ∈ dlsZoom c hr ⁻¹' frontier 𝔹
    rw [Homeomorph.preimage_frontier,dlsZoom_preimage_unit]
    exact hx.2
  rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at he
  obtain ⟨t,ht,he'⟩ := dlsUnitCircle_surj he
  have he'' : dlsCirclePoint c r t = x := by
    rw [dlsCirclePoint,he',← dlsZoom_symm c hr,Homeomorph.symm_apply_apply]
  exact ⟨t,⟨show ¬P (dlsCirclePoint c r t) by rw [he'']; exact hx.1,ht⟩,he''⟩

end LeanGeometry.QValued
