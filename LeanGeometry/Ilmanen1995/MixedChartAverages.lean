module

public import LeanGeometry.Ilmanen1995.SurfaceKernelBounds
import all LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.FrozenSurfaceKernel
import all LeanGeometry.Ilmanen1995.ScaledSurfaceKernels
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.SurfaceAverageLimit
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.SurfaceKernelBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Coarse and fine difference estimates for local kernel integrals -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {g w : Plane → ℝ} {k : ℕ} {B C D A t r : ℝ} {x : Plane} {l : List Plane}

private noncomputable def averageAt (g w : Plane → ℝ) (t : ℝ) (x : Plane) :=
  ∫ z, g (zoom t x z) * w z

private theorem KernelBound.integrable_mul (hg : KernelBound g B C k)
    (ht : 0 < t) {U : Set Plane} (hU : IsOpen U) (hw : ContinuousOn w U)
    (hx : Metric.closedBall x (B*t) ⊆ U) :
    Integrable (fun z ↦ g (zoom t x z)*w z) :=
  test_times hU (hg.1.continuous.comp (zoom_smooth t x).continuous)
    (compact_ball (zoom_support hg.2.1 ht x)) ((zoom_support hg.2.1 ht x).trans hx) hw

private theorem shift_ball (l : List Plane) (h : Plane)
    (hh : ‖h‖ ≤ r) (z : Plane) (hz : ‖z-(x+h)‖ ≤ l.length*r) :
    ‖z-x‖ ≤ (h::l).length*r := by
  have h' := norm_sub_le_norm_sub_add_norm_sub z (x+h) x
  rw [add_sub_cancel_left] at h'
  rw [List.length_cons,Nat.cast_add,Nat.cast_one]
  linarith

private theorem mixed_integral {H : Plane → Plane → ℝ} (hr : 0 ≤ r)
    (hl : ∀ h ∈ l, ‖h‖ ≤ r)
    (h : ∀ y, ‖y-x‖ ≤ l.length*r → Integrable (H y)) :
    Integrable (fun z ↦ mixed l (fun y ↦ H y z) x) ∧
    mixed l (fun y ↦ ∫ z, H y z) x = ∫ z, mixed l (fun y ↦ H y z) x := by
  induction l generalizing x with
  | nil => exact ⟨h x (by simp),rfl⟩
  | cons a l ih =>
    have hl' : ∀ u ∈ l, ‖u‖ ≤ r := fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)
    obtain ⟨hi,he⟩ := ih (x := x+a) hl'
      (fun y hy ↦ h y (shift_ball l a (hl a (by simp)) _ hy))
    obtain ⟨hi',he'⟩ := ih (x := x) hl'
      (fun y hy ↦ h y (by rw [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith))
    refine ⟨hi.sub hi',?_⟩
    change _ - _ = ∫ z, mixed l (fun y ↦ H y z) (x+a) - mixed l (fun y ↦ H y z) x
    rw [integral_sub hi hi',← he,← he']

private theorem mixed_translate (l : List Plane) (g w : Plane → ℝ) (x z : Plane) (t : ℝ) :
    mixed l (fun y ↦ g (zoom t y z)*w z) x =
      mixed (l.map (fun h ↦ -(t⁻¹ • h))) g (zoom t x z) * w z := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih =>
    have he : zoom t (x+h) z = zoom t x z + -(t⁻¹ • h) := by unfold zoom; module
    simp only [List.map_cons,mixed,fwdDiff,ih,he,sub_mul]

private noncomputable def diskArea : ℝ :=
  volume.real (Metric.ball (0:Plane) 1)

private theorem diskArea_pos : 0 < diskArea := by
  let := planeHaar
  exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos _
    ⟨0,Metric.mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne

private theorem integral_ball_bound {F : Plane → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ z ∉ Metric.closedBall x R, F z = 0)
    (hb : ∀ z ∈ Metric.closedBall x R, ‖F z‖ ≤ A) :
    ‖∫ z, F z‖ ≤ A * (R^2 * diskArea) := by
  let := planeHaar
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  exact (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hb).trans_eq (by
    rw [Measure.addHaar_real_closedBall _ _ hR,Module.finrank_prod,Module.finrank_self]; rfl)

private theorem KernelBound.bound (hg : KernelBound g B C k)
    (hB : 0 < B) (ht : 0 < t) (hw : ∀ z ∈ Metric.closedBall x (B*t), ‖w z‖ ≤ A) :
    ‖averageAt g w t x‖ ≤ C*A*((B*t)^2 * diskArea) := by
  apply integral_ball_bound (by positivity)
  · intro z hz
    have he : (g ∘ zoom t x) z = 0 :=
      notMem_support.mp fun h ↦ hz (zoom_support hg.2.1 ht x (subset_tsupport _ h))
    rw [comp_apply] at he
    rw [he,zero_mul]
  · intro z hz
    rw [norm_mul]
    exact mul_le_mul (hg.2.2.1 _) (hw _ hz) (norm_nonneg _) ((norm_nonneg _).trans (hg.2.2.1 z))

private theorem KernelBound.mixed_bound_large (hg : KernelBound g B C k)
    {U : Set Plane} (hU : IsOpen U) (hw : ContinuousOn w U) (hC : 0 < C)
    (hr : 0 < r) (ht : 0 < t) (hD : 0 < D)
    (he : l.length = k) (hl : ∀ h ∈ l, ‖h‖ ≤ r)
    (hd : B*t + k*r ≤ D*t) (hs : Metric.closedBall x (D*t) ⊆ U)
    (hb : ∀ z ∈ Metric.closedBall x (D*t), ‖w z‖ ≤ A) :
    ‖mixed l (averageAt g w t) x‖ ≤ (C*(r/t)^k)*A*((D*t)^2*diskArea) := by
  have hi (y : Plane) (hy : ‖y-x‖ ≤ l.length*r) :
      Metric.closedBall y (B*t) ⊆ Metric.closedBall x (D*t) := by
    intro z hz
    rw [he,← dist_eq_norm] at hy
    rw [Metric.mem_closedBall] at hz ⊢
    linarith [dist_triangle z y x]
  have hh := mixed_integral (H := fun y z ↦ g (zoom t y z)*w z) hr.le hl
    (fun y hy ↦ hg.integrable_mul ht hU hw ((hi y hy).trans hs))
  unfold averageAt
  rw [hh.2]
  apply integral_ball_bound (by positivity)
  · intro z hz
    apply norm_le_zero_iff.mp
    rw [← mul_zero ((2:ℝ)^l.length)]
    apply mixed_bound hr.le hl
    intro y hy
    have h : (g ∘ zoom t y) z = 0 := notMem_support.mp fun h ↦
      hz (hi y hy (zoom_support hg.2.1 ht y (subset_tsupport _ h)))
    rw [comp_apply] at h
    simp [h]
  · intro z hz
    rw [mixed_translate,norm_mul]
    refine mul_le_mul ?_ (hb z hz) (norm_nonneg _) (by positivity)
    have hl' : ∀ h ∈ l.map (fun v ↦ -(t⁻¹ • v)), ‖h‖ ≤ r/t := by
      intro h hh
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
      rw [norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hl v hv) ht.le
    have h := mixed_derivative_bound (x := zoom t x z) (div_pos hr ht).le hl' hg.1 hC.le
      (by rw [List.length_map,he]; exact hg.2.2.2)
    rwa [List.length_map,he] at h

private theorem KernelBound.mixed_bound_small (hg : KernelBound g B C k)
    (hB : 0 < B) (ht : 0 < t) (hr : 0 < r)
    (he : l.length = k) (hl : ∀ h ∈ l, ‖h‖ ≤ r)
    (hd : B*t + k*r ≤ D*r)
    (hb : ∀ z ∈ Metric.closedBall x (D*r), ‖w z‖ ≤ A) :
    ‖mixed l (averageAt g w t) x‖ ≤ 2^k * (C*A*((B*t)^2*diskArea)) := by
  rw [← he]
  apply mixed_bound hr.le hl
  intro y hy
  apply hg.bound hB ht
  intro z hz
  apply hb
  rw [he,← dist_eq_norm] at hy
  rw [Metric.mem_closedBall] at hz ⊢
  linarith [dist_triangle z y x]

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
