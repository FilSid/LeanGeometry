module

public import LeanGeometry.Ilmanen1995.ScaledSurfaceKernels
import all LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.FrozenSurfaceKernel
import all LeanGeometry.Ilmanen1995.ScaledSurfaceKernels
import all LeanGeometry.Geometry.Submanifold.Variation.Chart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The exact dyadic identity on an open parameter patch -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Plane →L[ℝ] E}

open Huisken1990
variable (P : Profiles)
variable {x y : Plane} {R t : ℝ}
variable {U : Set Plane} {u : Plane → ℝ} {B : ℝ}

private theorem planeHaar : (volume : Measure Plane).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

private theorem compact_ball {f : Plane → ℝ}
    (hs : tsupport f ⊆ Metric.closedBall x t) : HasCompactSupport f :=
  (isCompact_closedBall x t).of_isClosed_subset (isClosed_tsupport _) hs

private theorem test_times (hU : IsOpen U)
    {g : Plane → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ U) (hu : ContinuousOn u U) :
    Integrable (fun z ↦ g z * u z) :=
  (continuous_mul_of_tsupport_subset hU hg hu hs).integrable_of_hasCompactSupport hc.mul_right

private theorem integrate_flux (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    {A : Fin 2 → Plane → ℝ} (hA : ∀ i, ContDiff ℝ 1 (A i))
    (hc : ∀ i, HasCompactSupport (A i)) (hs : ∀ i, tsupport (A i) ⊆ U) :
    (∫ z, (∑ i, fderiv ℝ (A i) z (frame i))*u z) =
      -(∫ z, ∑ i, fderiv ℝ u z (frame i)*A i z) := by
  let := planeHaar
  have h1 (i : Fin 2) : Integrable (fun z ↦ fderiv ℝ (A i) z (frame i)*u z) :=
    test_times hU (((hA i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hc i).fderiv_apply ℝ (frame i))
      ((tsupport_fderiv_apply_subset ℝ (frame i)).trans (hs i)) hu.continuousOn
  have h2 (i : Fin 2) : Integrable (fun z ↦ A i z*fderiv ℝ u z (frame i)) :=
    test_times hU (hA i).continuous (hc i) (hs i)
      ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have hh (i : Fin 2) : (∫ z, A i z * fderiv ℝ u z (frame i)) =
      -(∫ z, fderiv ℝ (A i) z (frame i) * u z) := by
    simpa using integral_cutoff_divergence_on_open volume (fun _ : Unit ↦ frame i)
      hU (hA i) (hc i) (hs i) (B := fun _ ↦ u) (fun _ ↦ hu)
  simp_rw [Finset.sum_mul,show ∀ i z, fderiv ℝ u z (frame i)*A i z = _ from
    fun _ _ ↦ mul_comm _ _]
  rw [integral_finsetSum _ (fun i _ ↦ h1 i),integral_finsetSum _ (fun i _ ↦ h2 i)]
  simp only [hh,Finset.sum_neg_distrib,neg_neg]

private noncomputable def Profiles.average (L : Plane →L[ℝ] E) (u : Plane → ℝ)
    (t : ℝ) (x : Plane) := ∫ y, P.scaledKernel L t x y * u y

omit [FiniteDimensional ℝ E] in
private theorem Profiles.kernel_integrable (hU : IsOpen U) (hu : ContinuousOn u U)
    (hB : 0 < B) (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (ht : 0 < t)
    (hs : Metric.closedBall x (B*t) ⊆ U) :
    Integrable (fun y ↦ P.scaledKernel L t x y * u y) :=
  test_times hU (P.smooth_scaledKernel L t x).continuous
    (compact_ball (P.support_kernel hB hl ht x)) ((P.support_kernel hB hl ht x).trans hs) hu

omit [FiniteDimensional ℝ E] in
private theorem Profiles.scale_identity (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hB : 0 < B) (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (hi : Injective L) (ht : 0 < t)
    (hs : Metric.closedBall x (B*t) ⊆ U) :
    P.average L u t x - P.average L u (t/2) x =
      -(∫ z, ∑ i, fderiv ℝ (P.potential L ∘ zoom t x) z (frame i) *
        raised L (fderiv ℝ u z) i) := by
  have hh := P.kernel_integrable hU hu.continuousOn hB hl ht hs
  have hh' := P.kernel_integrable hU hu.continuousOn hB hl (half_pos ht)
    ((Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (half_le_self ht.le) hB.le)).trans hs)
  have hd (i : Fin 2) : ContDiff ℝ 1 (P.scaledFlux L t x i) :=
    (contDiff_const (c := t⁻¹)).mul (((P.smooth_flux i L).comp (zoom_smooth t x)).of_le
      (by simp))
  have h := integrate_flux hU hu hd (fun i ↦ compact_ball (P.support_flux hB hl ht x i))
    (fun i ↦ (P.support_flux hB hl ht x i).trans hs)
  rw [average,average,← integral_sub hh hh']
  simp_rw [P.scaled_divergence,sub_mul] at h
  rw [h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [raised_pair]
  simp_rw [P.raised_flux hi]

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
