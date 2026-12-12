module

public import LeanGeometry.GMT.QValued.DLSRadialMeasure
public import Mathlib.MeasureTheory.Integral.Average
import LeanGeometry.GMT.QValued.DLSComplexPlanarBall
import Mathlib.MeasureTheory.Covering.Differentiation

/-!
# Lebesgue points for homogeneous extensions

Dilation carries the averages on any fixed sphere to those on almost
every concentric sphere, where differentiation applies.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m : ℕ}
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
variable [NeZero m] {r : ℝ}

/-- Recovery of every point from its radius and direction, including the center. -/
theorem dls_center_add_direction (x y : X) : x + dist y x • (dlsDirection x y).val = y := by
  by_cases h : y = x
  · simp [h]
  · simp only [dlsDirection,dite_eq_right h,dist_eq_norm,smul_inv_smul₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)),add_sub_cancel]

theorem dls_radial_locallyIntegrable (x : X) {u : S → ℝ} (hu : Integrable u σ) :
    LocallyIntegrable (u ∘ dlsDirection x) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R,hR,hsub⟩ := hK.isBounded.subset_ball_lt 0 x
  refine IntegrableOn.mono_set ?_ hsub
  simpa only [Function.comp_def,one_mul] using
    (IsDLSShell.ball x hR).integrable_product (w := fun _ => 1)
      ((show Continuous fun t : ℝ => t^(m-1) * 1 by fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) hu

private theorem zoom_direction (x y : X) (hr : 0 < r) :
    dlsDirection 0 (dlsZoom x hr y) = dlsDirection x y := by
  by_cases h : y = x
  · simp [h,dlsDirection,dlsZoom_apply]
  have he : dlsZoom x hr y = 0 + (r⁻¹ * dist y x) • (dlsDirection x y).val := by
    rw [dlsZoom_apply,zero_add,mul_smul,← eq_sub_iff_add_eq'.mpr (dls_center_add_direction x y)]
  rw [he,dls_direction_polar _ (mul_pos (inv_pos.mpr hr) (dist_pos.mpr h))]

private theorem zoom_average (x : X) (hr : 0 < r) (u : S → ℝ) (θ : S) (s : ℝ) :
    (⨍ y in closedBall (x + r • θ.val) s, ‖u (dlsDirection x y) - u θ‖) =
      ⨍ z in closedBall θ.val (s / r), ‖u (dlsDirection 0 z) - u θ‖ := by
  have he : dlsZoom x hr (x + r • θ.val) = θ.val := by
    rw [dlsZoom_apply,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  have hpre : dlsZoom x hr ⁻¹' closedBall θ.val (s/r) = closedBall (x + r • θ.val) s := by
    ext y
    rw [mem_preimage,mem_closedBall,mem_closedBall,← div_le_div_iff_of_pos_right hr (a := dist y (x + r • θ.val)) (b := s), ← dlsZoom_dist x hr,he]
  rw [← dlsZoom_average x hr _ (fun z => ‖u (dlsDirection 0 z) - u θ‖), hpre]
  simp only [zoom_direction]

theorem dls_ae_lebesgue_polar (x : X) (hr : 0 < r) {u : S → ℝ} (hu : Integrable u σ) :
    ∀ᵐ θ : S ∂σ, Tendsto
      (fun s => ⨍ y in closedBall (x + r • θ.val) s, ‖u (dlsDirection x y) - u θ‖)
        (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᵐ y ∂volume.restrict (ball x 1), Tendsto
      (fun s => ⨍ z in closedBall y s, ‖u (dlsDirection x z) - u (dlsDirection x y)‖)
      (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
      volume (dls_radial_locallyIntegrable x hu) 1)] with y hy
    refine hy (fun _ => y) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using
      mem_closedBall_self (mul_nonneg zero_le_one (show 0 < s from hs).le)
  have : NeZero ((volume : Measure ℝ).restrict (Ioo 0 1)) := ⟨by
    rw [Ne,Measure.restrict_eq_zero]
    exact (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr zero_lt_one)).ne'⟩
  obtain ⟨t,ht,h⟩ := ((ae_restrict_mem measurableSet_Ioo).and (dls_ae_spheres hp)).exists
  have ht₀ : 0 < t := ht.1
  filter_upwards [h] with θ hθ
  rw [dls_direction_polar x ht₀ θ] at hθ
  have hlim : Tendsto (fun s : ℝ => s / r * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)).div_const r).mul_const t
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos (div_pos hs hr) ht₀
  refine (hθ.comp hlim).congr' (.of_forall fun s => ?_)
  simp only [Function.comp_apply,zoom_average x ht₀,zoom_average x hr,mul_div_cancel_right₀ _ ht₀.ne']

end LeanGeometry.QValued
