module

public import LeanGeometry.Ilmanen1995.FrozenChartEquation
import all LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.FrozenSurfaceKernel
import all LeanGeometry.Ilmanen1995.ScaledSurfaceKernels
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.SurfaceAverageLimit
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.SurfaceKernelBounds
import all LeanGeometry.Ilmanen1995.MixedChartAverages
import all LeanGeometry.Ilmanen1995.FrozenChartEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Finite difference estimates across the averaging scales -/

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
variable {H : Fin 2 → Plane → ℝ} {b : Plane → ℝ} {c : ℝ}

private noncomputable def cost (a A C D B : ℝ) :=
  A*C*B^2*diskArea*(2*D^(a-1)+D^(a-2))

private theorem cost_pos (a : ℝ) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (hB : 0 < B) :
    0 < cost a A C D B := by have := diskArea_pos; unfold cost; positivity

private def ErrorsAt (H : Fin 2 → Plane → ℝ) (b : Plane → ℝ) (x : Plane)
    (s a C : ℝ) : Prop :=
  ∀ z ∈ Metric.closedBall x s, (∀ i, ‖H i z‖ ≤ C*s^(a-1)) ∧ ‖b z‖ ≤ C*s^(a-2)

omit [FiniteDimensional ℝ E] in
private theorem Profiles.coarse_increment
    (he : FrozenEquation U u L H b c) (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hB : 0 < B) (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (hi : Injective L)
    (ht : 0 < t) (hr : 0 < r) (hh : ∀ h ∈ l, ‖h‖ ≤ r) (hn : 0 < k) (hk : l.length = k)
    (hA : 0 < A) (hD : 0 < D) (hp : P.Bounds L B A k)
    (hs : Metric.closedBall x (D*t) ⊆ U) (hd : B*t+k*r ≤ D*t)
    (hb : ErrorsAt H b x (D*t) a C) :
    ‖mixed l (P.average L u t) x - mixed l (P.average L u (t/2)) x‖ ≤
      cost a A C D D * ((r/t)^k * t^a) := by
  have h := P.mixed_error_bound he hU hu hB hl hi ht hr hh (by rwa [hk])
    ((Metric.closedBall_subset_closedBall (by rwa [hk])).trans hs)
    (fun i ↦ (hp.2.2 i).mixed_bound_large hU (he.1 i) hA hr ht hD hk hh hd hs
      (fun z hz ↦ (hb z hz).1 i))
    (hp.2.1.mixed_bound_large hU he.2.1 hA hr ht hD hk hh hd hs
      (fun z hz ↦ (hb z hz).2))
  refine h.trans_eq ?_
  unfold cost
  rw [Real.mul_rpow hD.le ht.le,Real.mul_rpow hD.le ht.le,
    Real.rpow_sub ht,Real.rpow_sub ht,Real.rpow_one,Real.rpow_two]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem Profiles.fine_increment
    (he : FrozenEquation U u L H b c) (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hB : 0 < B) (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (hi : Injective L)
    (ht : 0 < t) (hr : 0 < r) (hh : ∀ h ∈ l, ‖h‖ ≤ r) (hn : 0 < k) (hk : l.length = k)
    (hA : 0 < A) (hD : 0 < D) (hp : P.Bounds L B A k)
    (hs : Metric.closedBall x (D*r) ⊆ U) (hd : B*t+k*r ≤ D*r)
    (hb : ErrorsAt H b x (D*r) a C) (hC : 0 < C) (ht' : t ≤ r) :
    ‖mixed l (P.average L u t) x - mixed l (P.average L u (t/2)) x‖ ≤
      (2^k * cost a A C D B) * t * r^(a-1) := by
  have h := P.mixed_error_bound he hU hu hB hl hi ht hr hh (by rwa [hk])
    ((Metric.closedBall_subset_closedBall (by rwa [hk])).trans hs)
    (fun i ↦ (hp.2.2 i).mixed_bound_small hB ht hr hk hh hd
      (fun z hz ↦ (hb z hz).1 i))
    (hp.2.1.mixed_bound_small hB ht hr hk hh hd (fun z hz ↦ (hb z hz).2))
  refine h.trans ?_
  unfold cost
  rw [Real.mul_rpow hD.le hr.le,Real.mul_rpow hD.le hr.le,
    Real.rpow_sub hr,Real.rpow_sub hr,Real.rpow_one,Real.rpow_two]
  have := diskArea_pos
  field_simp
  linarith [mul_le_mul_of_nonneg_right ht' (Real.rpow_nonneg hD.le (a-2))]

omit [FiniteDimensional ℝ E] in
private theorem Profiles.initial_bound
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hr : 0 < r) (hh : ∀ h ∈ l, ‖h‖ ≤ r) (hk : l.length = k)
    (hA : 0 < A) (hD : 0 < D) (hp : P.Bounds L B A k)
    (hs : Metric.closedBall x (D*t) ⊆ U) (hd : B*t+k*r ≤ D*t)
    (ha : 0 < a) (hR : 0 < R) (ht : R/2 ≤ t)
    {M : ℝ} (hM : 0 < M) (hb : ∀ z ∈ Metric.closedBall x (D*t), ‖u z‖ ≤ M) :
    ‖mixed l (P.average L u t) x‖ ≤
      (A*M*D^2*diskArea/(R/2)^a) * ((r/t)^k * t^a) := by
  have ht0 := (half_pos hR).trans_le ht
  have h := hp.1.mixed_bound_large hU hu.continuousOn hA hr ht0 hD hk hh hd hs hb
  rw [P.average_mixed,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  have := diskArea_pos
  refine le_trans (b := (A*M*D^2*diskArea/(R/2)^a) * ((r/t)^k * (R/2)^a)) ?_ ?_
  · apply le_of_eq
    field_simp
  · gcongr

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
