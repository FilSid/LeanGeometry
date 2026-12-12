module

public import LeanGeometry.GMT.QValued.Sobolev
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-! # Surface integrals and radial disintegration

DLS Proposition 3.2 and Definition 3.13. The surface element is the
angular part of Lebesgue measure, scaled by r^(m−1). Its normalization
is fixed by the polar integration formula, so no unit sphere area
factor is left in the derivative of a ball integral.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric TauCeti
open scoped ENNReal Topology
variable {m : ℕ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "I" => Ioi (0:ℝ)
local notation "ρ" => Measure.volumeIoiPow (m-1)

/-- Surface integral on the sphere of center x and radius r > 0. -/
@[expose] def dlsSurfaceIntegral (x : Source m) (r : ℝ) (g : Source m → ℝ) : ℝ :=
  r^(m-1) * ∫ θ : S, g (x + r • (θ : X)) ∂σ

theorem dls_dist_polar (x : X) {r : ℝ} (hr : 0 ≤ r) (θ : S) :
    dist (x + r • (θ : X)) x = r := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_of_mem_sphere θ,
    mul_one,Real.norm_of_nonneg hr]

/-- The radial measure and Lebesgue measure have the same null sets
on the open positive half-line. -/
theorem dls_volumeIoiPow_ae {k : ℕ} {P : ℝ → Prop} :
    (∀ᵐ r ∂volume.restrict I, P r) ↔
      ∀ᵐ r : I ∂Measure.volumeIoiPow k, P r := by
  rw [ae_restrict_iff_subtype measurableSet_Ioi,Measure.volumeIoiPow,ae_withDensity_iff
    (by fun_prop)]
  exact ⟨fun h => h.mono fun _ hr _ => hr,fun h => h.mono fun r hr =>
    hr (ENNReal.ofReal_pos.mpr (pow_pos (show 0 < r.val from r.2) _)).ne'⟩

theorem dls_volumeIoiPow_integrable {k : ℕ} {g : ℝ → ℝ} :
    IntegrableOn (fun r => r^k * g r) I ↔
      Integrable (fun r : I => g r) (Measure.volumeIoiPow k) := by
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi,Measure.volumeIoiPow,
    integrable_withDensity_iff (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards with r
  rw [Function.comp_apply,ENNReal.toReal_ofReal (pow_nonneg
    (show 0 < (r:ℝ) from r.2).le _),mul_comm]

variable [NeZero m]

/-- Polar coordinates transport the product measure to volume. -/
theorem dls_polar_mp (x : X) :
    MeasurePreserving (fun z : I × S => x + (z.1:ℝ) • (z.2:X)) ((ρ).prod σ) volume := by
  have hu := (volume : Measure X).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ X = m by simp [Source]] at hu
  have hv := measurePreserving_subtype_coe (μa := (volume : Measure X))
    (measurableSet_singleton (0:X)).compl
  rw [restrict_compl_singleton] at hv
  exact (measurePreserving_add_left volume x).comp (hv.comp
    ((MeasurePreserving.symm (homeomorphUnitSphereProd X).toMeasurableEquiv hu).comp
      Measure.measurePreserving_swap))

variable {x : Source m} {R : ℝ} {f : Source m → ℝ}

/-- Almost-everywhere properties in the ball hold at surface-almost
every point on almost every concentric sphere. -/
theorem dls_ae_spheres {P : X → Prop} (hp : ∀ᵐ y ∂volume.restrict (ball x R), P y) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ᵐ θ : S ∂σ, P (x + r • (θ : X)) := by
  have ht := (dls_polar_mp x).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_ball).mp hp)
  have h : ∀ᵐ r ∂volume.restrict I, ∀ᵐ θ : S ∂σ,
      x + r • (θ : X) ∈ ball x R → P (x + r • (θ : X)) :=
    (dls_volumeIoiPow_ae (k := m-1)).mpr (Measure.ae_ae_of_ae_prod ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h] with r hr hr'
  exact hr'.mono fun θ hθ => hθ (mem_ball.mpr ((dls_dist_polar x hr.1.le θ).trans_lt hr.2))

omit [NeZero m] in
private theorem polar_truncate {r : ℝ} (hr : r ∈ Ioo 0 R) :
    (fun θ : S => (ball x R).indicator f (x + r • (θ : X))) =
      (fun θ : S => f (x + r • (θ : X))) := by
  funext θ
  exact indicator_of_mem (mem_ball.mpr ((dls_dist_polar x hr.1.le θ).trans_lt hr.2)) f

/-- Integrability of the restriction and of the resulting surface integral. -/
theorem dls_integrable_spheres (hf : IntegrableOn f (ball x R)) :
    (∀ᵐ r ∂volume.restrict (Ioo 0 R),
      Integrable (fun θ : S => f (x + r • (θ : X))) σ) ∧
      IntegrableOn (fun r => dlsSurfaceIntegral x r f) (Ioo 0 R) := by
  have hp := (dls_polar_mp x).integrable_comp_of_integrable
    (hf.integrable_indicator measurableSet_ball)
  constructor
  · have h : ∀ᵐ r ∂volume.restrict I, Integrable
        (fun θ : S => (ball x R).indicator f (x + r • (θ : X))) σ :=
      (dls_volumeIoiPow_ae (k := m-1)).mpr hp.prod_right_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h] with r hr hr'
    rwa [polar_truncate hr] at hr'
  · have h : IntegrableOn (fun r : ℝ => r^(m-1) *
        ∫ θ : S, (ball x R).indicator f (x + r • (θ : X)) ∂σ) I :=
      dls_volumeIoiPow_integrable.mpr hp.integral_prod_left
    exact (h.mono_set Ioo_subset_Ioi_self).congr_fun
      (fun r hr => by dsimp only [dlsSurfaceIntegral]; rw [polar_truncate (x := x) (f := f) hr]) measurableSet_Ioo

/-- Coarea for the distance from a point. -/
theorem dls_integral_ball_spheres (hf : IntegrableOn f (ball x R)) :
    (∫ y in ball x R, f y) = ∫ r in Ioo 0 R, dlsSurfaceIntegral x r f := by
  have he : MeasurableEmbedding (fun y : X => x + y) := (Homeomorph.addLeft x).measurableEmbedding
  have ht := measurePreserving_add_left volume x
  have hs : (fun y : X => x + y) ⁻¹' ball x R = ball 0 R := by
    ext y
    simp [mem_ball,dist_eq_norm]
  have hi := (ht.integrableOn_comp_preimage he).mpr hf
  rw [hs] at hi
  rw [← ht.setIntegral_preimage_emb he,hs]
  simpa only [show Module.finrank ℝ X = m by simp [Source],Function.comp_apply,smul_eq_mul,
    dlsSurfaceIntegral] using setIntegral_ball_zero_eq_integral_Ioo hi

end LeanGeometry.QValued
