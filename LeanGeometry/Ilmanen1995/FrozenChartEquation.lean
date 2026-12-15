module

public import LeanGeometry.Ilmanen1995.MixedChartAverages
import all LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.FrozenSurfaceKernel
import all LeanGeometry.Ilmanen1995.ScaledSurfaceKernels
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.SurfaceAverageLimit
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.SurfaceKernelBounds
import all LeanGeometry.Ilmanen1995.MixedChartAverages
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The frozen equation and differences of local averages -/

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
variable {k : ℕ} {C D A a R r : ℝ} {l : List Plane}

/-- At a single frozen metric, the scalar equation is written with
a flux error H and a source error b measured from a constant c. -/
private def FrozenEquation (U : Set Plane) (u : Plane → ℝ) (L : Plane →L[ℝ] E)
    (H : Fin 2 → Plane → ℝ) (b : Plane → ℝ) (c : ℝ) : Prop :=
  (∀ i, ContinuousOn (H i) U) ∧ ContinuousOn b U ∧
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ z, ∑ i, fderiv ℝ φ z (frame i)*raised L (fderiv ℝ u z) i) =
      (∫ z, ∑ i, fderiv ℝ φ z (frame i)*H i z) + (∫ z, φ z * b z) + c * ∫ z, φ z

private def FrozenEstimate (U : Set Plane) (u : Plane → ℝ) (L : Plane →L[ℝ] E)
    (x : Plane) (a C R : ℝ) : Prop :=
  ∃ H b c, FrozenEquation U u L H b c ∧ ∀ s ∈ Ioc (0:ℝ) R, ∀ z ∈ Metric.closedBall x s,
    (∀ i, ‖H i z‖ ≤ C*s^(a-1)) ∧ ‖b z‖ ≤ C*s^(a-2)

variable {H : Fin 2 → Plane → ℝ} {b : Plane → ℝ} {c : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem Profiles.scale_error
    (he : FrozenEquation U u L H b c) (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hB : 0 < B) (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (hi : Injective L) (ht : 0 < t)
    (hs : Metric.closedBall x (B*t) ⊆ U) :
    P.average L u t x - P.average L u (t/2) x =
      -(t⁻¹ * (averageAt (P.gradientComponent L 0) (H 0) t x +
        averageAt (P.gradientComponent L 1) (H 1) t x) + averageAt (P.potential L) b t x +
        c * ∫ z, P.potential L (t⁻¹ • z)) := by
  have hs' := P.support_potential hB hl ht x
  have hφ := P.smooth_test L t x
  have hd (i : Fin 2) :
      Integrable (fun z ↦ fderiv ℝ (P.potential L ∘ zoom t x) z (frame i)*H i z) :=
    test_times hU ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((compact_ball hs').fderiv_apply ℝ (frame i))
      ((tsupport_fderiv_apply_subset ℝ (frame i)).trans (hs'.trans hs)) (he.1 i)
  let := planeHaar
  have hh : (∫ z, (P.potential L ∘ zoom t x) z) = ∫ z, P.potential L (t⁻¹ • z) :=
    integral_sub_right_eq_self (fun z ↦ P.potential L (t⁻¹ • z)) x
  rw [P.scale_identity hU hu hB hl hi ht hs,he.2.2 _ hφ (compact_ball hs') (hs'.trans hs),
    integral_finsetSum _ (fun i _ ↦ hd i),Fin.sum_univ_two,hh]
  simp_rw [P.differential,mul_assoc,integral_const_mul]
  rw [← mul_add]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem Profiles.mixed_limit (hU : IsOpen U) (hu : ContinuousOn u U)
    (hi : Injective L) (hB : 0 < B) (hl : ∀ z, ‖z‖ ≤ B*‖L z‖)
    (hr : 0 < r) (hh : ∀ h ∈ l, ‖h‖ ≤ r)
    (hs : Metric.closedBall x (l.length*r) ⊆ U) :
    Tendsto (fun t ↦ mixed l (P.average L u t) x) (𝓝[>] 0)
      (𝓝 (P.mass L * mixed l u x)) := by
  induction l generalizing x with
  | nil => exact P.average_limit hU hu (hs (by simp)) hi hB hl
  | cons a l ih =>
    have hl' : ∀ h ∈ l, ‖h‖ ≤ r := fun h h' ↦ hh h (List.mem_cons_of_mem _ h')
    have h1 := ih (x := x+a) hl' (by
      intro z hz
      apply hs
      rw [Metric.mem_closedBall,dist_eq_norm] at hz ⊢
      exact shift_ball l a (hh a (by simp)) _ hz)
    have h2 := ih (x := x) hl' ((Metric.closedBall_subset_closedBall (by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith)).trans hs)
    simpa only [mixed,fwdDiff,mul_sub] using h1.sub h2

private theorem mixed_error {f g f₀ f₁ f₂ : Plane → ℝ} (α β : ℝ)
    (hr : 0 < r) (hl : ∀ h ∈ l, ‖h‖ ≤ r)
    (h : ∀ y, ‖y-x‖ ≤ l.length*r →
      f y - g y = -(α*(f₀ y+f₁ y) + f₂ y + β)) :
    mixed l f x - mixed l g x =
      -(α*(mixed l f₀ x+mixed l f₁ x) + mixed l f₂ x + mixed l (fun _ ↦ β) x) := by
  induction l generalizing x with
  | nil => exact h x (by simp)
  | cons a l ih =>
    have hl' : ∀ h ∈ l, ‖h‖ ≤ r := fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)
    have h1 := ih (x := x+a) hl' (fun y hy ↦ h y (shift_ball l a (hl a (by simp)) y hy))
    have h2 := ih (x := x) hl' (fun y hy ↦ h y (by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith))
    simp only [mixed,fwdDiff]
    linarith

private theorem mixed_constant (c : ℝ) (hl : 0 < l.length) (x : Plane) :
    mixed l (fun _ ↦ c) x = 0 := by
  induction l generalizing x with
  | nil => simp at hl
  | cons a l ih =>
    by_cases h : l = []
    · subst l
      simp [mixed]
    have hh : 0 < l.length := List.length_pos_iff.mpr h
    simp only [mixed,fwdDiff,ih hh,sub_self]

omit [FiniteDimensional ℝ E] in
private theorem Profiles.mixed_error_bound
    (he : FrozenEquation U u L H b c) (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hB : 0 < B) (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (hi : Injective L)
    (ht : 0 < t) (hr : 0 < r) (hh : ∀ h ∈ l, ‖h‖ ≤ r) (hn : 0 < l.length)
    (hs : Metric.closedBall x (B*t+l.length*r) ⊆ U)
    {M N : ℝ}
    (hH : ∀ i, ‖mixed l (averageAt (P.gradientComponent L i) (H i) t) x‖ ≤ M)
    (hb : ‖mixed l (averageAt (P.potential L) b t) x‖ ≤ N) :
    ‖mixed l (P.average L u t) x - mixed l (P.average L u (t/2)) x‖ ≤
      t⁻¹*(M+M) + N := by
  have h (y : Plane) (hy : ‖y-x‖ ≤ l.length*r) : Metric.closedBall y (B*t) ⊆ U := by
    intro z hz
    apply hs
    rw [Metric.mem_closedBall] at hz ⊢
    rw [← dist_eq_norm] at hy
    linarith [dist_triangle z y x]
  rw [mixed_error _ _ hr hh (fun y hy ↦ P.scale_error he hU hu hB hl hi ht (h y hy)),
    mixed_constant _ hn,add_zero,norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Real.norm_of_nonneg (inv_pos.mpr ht).le]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (hH _) (hH _))) (by positivity)) hb

omit [FiniteDimensional ℝ E] in
private theorem Profiles.average_mixed (L : Plane →L[ℝ] E) (u : Plane → ℝ)
    (t : ℝ) (l : List Plane) (x : Plane) :
    mixed l (P.average L u t) x = (t⁻¹)^2 * mixed l (averageAt (P.kernel L) u t) x := by
  induction l generalizing x with
  | nil =>
    simp only [mixed,id_eq,average,scaledKernel,averageAt,mul_assoc,integral_const_mul]
  | cons a l ih =>
    simp only [mixed,fwdDiff,ih,mul_sub]

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
