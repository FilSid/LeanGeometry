module

public import LeanGeometry.Ilmanen1995.SurfaceAverageLimit
public import LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.FrozenSurfaceKernel
import all LeanGeometry.Ilmanen1995.ScaledSurfaceKernels
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.SurfaceAverageLimit
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Uniform estimates for ellipsoidal kernels and their derivatives -/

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

private theorem smooth_deriv_parameter {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : D → Plane → F} (hg : ContDiff ℝ ∞ (uncurry g)) :
    ContDiff ℝ ∞ (fun z : D × Plane ↦ fderiv ℝ (g z.1) z.2) := by
  let j : Plane →L[ℝ] (D × Plane) := ContinuousLinearMap.inr ℝ D Plane
  have h (z : D × Plane) :
      fderiv ℝ (g z.1) z.2 = (fderiv ℝ (uncurry g) z).comp j := by
    have h1 : HasFDerivAt (fun y ↦ (z.1,y)) j z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
    exact (((hg.differentiable (by simp)) z).hasFDerivAt.comp z.2 h1).fderiv
  simp_rw [h]
  exact (hg.fderiv_right (by simp)).clm_comp contDiff_const

private theorem continuous_norm_parameter {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : D → Plane → F} (hg : ContDiff ℝ ∞ (uncurry g)) (k : ℕ) :
    Continuous (fun z : D × Plane ↦ ‖iteratedFDeriv ℝ k (g z.1) z.2‖) := by
  induction k generalizing F with
  | zero => simpa only [norm_iteratedFDeriv_zero] using (show
      Continuous (fun z : D × Plane ↦ ‖g z.1 z.2‖) from hg.continuous.norm)
  | succ k ih =>
    simp_rw [← norm_iteratedFDeriv_fderiv]
    exact ih (g := fun a ↦ fderiv ℝ (g a)) (smooth_deriv_parameter hg)

private theorem parameter_bound {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {g : D → Plane → ℝ} (hg : ContDiff ℝ ∞ (uncurry g))
    (a : D) (k : ℕ) (B : ℝ) :
    ∃ C > 0, ∀ b ∈ Metric.closedBall a 1, (∀ z, B < ‖z‖ → g b z = 0) →
      ∀ z, ‖iteratedFDeriv ℝ k (g b) z‖ ≤ C := by
  have hc := (isCompact_closedBall a 1).prod (isCompact_closedBall (0:Plane) B)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (continuous_norm_parameter hg k).continuousOn
  refine ⟨max C 1,by positivity,?_⟩
  intro b hb hz z
  by_cases h : z ∈ Metric.closedBall (0:Plane) B
  · simpa only [norm_norm] using (hC (b,z) ⟨hb,h⟩).trans (le_max_left C 1)
  · have hs : tsupport (g b) ⊆ Metric.closedBall (0:Plane) B := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro w hw
      rw [Metric.mem_closedBall,dist_zero_right]
      exact le_of_not_gt fun hn ↦ hw (hz w hn)
    rw [notMem_support.mp (fun hw ↦ h (hs (support_iteratedFDeriv_subset
      (𝕜 := ℝ) k hw))),norm_zero]
    positivity

private def KernelBound (g : Plane → ℝ) (B C : ℝ) (k : ℕ) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ z, B < ‖z‖ → g z = 0) ∧
    (∀ z, ‖g z‖ ≤ C) ∧ ∀ z, ‖iteratedFDeriv ℝ k g z‖ ≤ C

private theorem KernelBound.mono {g : Plane → ℝ} {C D : ℝ} {k : ℕ}
    (h : KernelBound g B C k) (he : C ≤ D) :
    KernelBound g B D k :=
  ⟨h.1,h.2.1,fun z ↦ (h.2.2.1 z).trans he,fun z ↦ (h.2.2.2 z).trans he⟩

private theorem kernel_family_bound {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {g : D → Plane → ℝ} (hg : ContDiff ℝ ∞ (uncurry g))
    (a : D) (k : ℕ) (B : ℝ) :
    ∃ C > 0, ∀ b ∈ Metric.closedBall a 1, (∀ z, B < ‖z‖ → g b z = 0) →
      KernelBound (g b) B C k := by
  obtain ⟨C,hC,h⟩ := parameter_bound hg a k B
  obtain ⟨D,hD,h'⟩ := parameter_bound hg a 0 B
  refine ⟨max C D,by positivity,?_⟩
  intro b hb hs
  refine ⟨hg.comp (contDiff_const (c := b) |>.prodMk contDiff_id),hs,?_,?_⟩
  · exact fun z ↦ by simpa using (h' b hb hs z).trans (le_max_right C D)
  · exact fun z ↦ (h b hb hs z).trans (le_max_left C D)

private def Profiles.Bounds (L : Plane →L[ℝ] E) (B C : ℝ) (k : ℕ) : Prop :=
  KernelBound (P.kernel L) B C k ∧ KernelBound (P.potential L) B C k ∧
    ∀ i, KernelBound (P.gradientComponent L i) B C k

private theorem Profiles.bounds_near (L : Plane →L[ℝ] E) (k : ℕ) (hB : 0 < B) :
    ∃ C > 0, ∀ᶠ M in 𝓝 L, (∀ z, ‖z‖ ≤ B*‖M z‖) → P.Bounds M B C k := by
  obtain ⟨c,hc,h1⟩ := kernel_family_bound P.smooth_kernel L k B
  obtain ⟨d,hd,h2⟩ := kernel_family_bound P.smooth_potential L k B
  have h (i : Fin 2) := kernel_family_bound
    (g := fun M ↦ P.gradientComponent M i) (P.smooth_gradient i) L k B
  obtain ⟨e,he,h3⟩ := h 0
  obtain ⟨f,hf,h4⟩ := h 1
  refine ⟨c+d+e+f,by positivity,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds L zero_lt_one] with M hM
  intro hl
  have hz := P.zero_outside hB hl
  refine ⟨(h1 M hM (fun z h ↦ (hz z h).1)).mono (by linarith),
    (h2 M hM (fun z h ↦ (hz z h).2.1)).mono (by linarith),?_⟩
  rw [Fin.forall_fin_two]
  exact ⟨(h3 M hM (fun z h ↦ ((hz z h).2.2 0).1)).mono (by linarith),
    (h4 M hM (fun z h ↦ ((hz z h).2.2 1).1)).mono (by linarith)⟩

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
