module

public import LeanGeometry.Ilmanen1995.ChartScaleEstimates
public import LeanGeometry.Ilmanen1995.SurfaceScaleSummation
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
import all LeanGeometry.Ilmanen1995.ChartScaleEstimates
import all LeanGeometry.Ilmanen1995.SurfaceScaleSummation
import all LeanGeometry.Ilmanen1995.DyadicSurfaceQuotients
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Interior difference estimates for scalar weak equations -/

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

private noncomputable def baseCost (k : ℕ) (a A B C D M R : ℝ) : ℝ :=
  A*M*D^2*diskArea/(R/2)^a + cost a A C D D + 2^k * cost a A C D B

private theorem baseCost_pos {M : ℝ} (k : ℕ) (a : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hR : 0 < R) :
    0 < baseCost k a A B C D M R := by
  have := cost_pos a hA hC hD hD
  have := cost_pos a hA hC hD hB
  have := diskArea_pos
  unfold baseCost
  positivity

omit [FiniteDimensional ℝ E] in
private theorem Profiles.difference_bound (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hB : 0 < B) (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) (hi : Injective L)
    (hn : 0 < k) (ha : 0 < a) (ha' : a < (k:ℝ))
    (hA : 0 < A) (hC : 0 < C) (hp : P.Bounds L B A k)
    {M : ℝ} (hM : 0 < M) (hR : 0 < R) (hD : D = B + 2*k)
    (hs : Metric.closedBall x (D*R) ⊆ U)
    (hb : ∀ z ∈ Metric.closedBall x (D*R), ‖u z‖ ≤ M)
    (hf : FrozenEstimate U u L x a C (D*R))
    (hr : r ∈ Ioc (0:ℝ) R) (hk : l.length = k) (hh : ∀ h ∈ l, ‖h‖ ≤ r) :
    let K := baseCost k a A B C D M R
    P.mass L * ‖mixed l u x‖ ≤ (2*K + K/(1-(1/2:ℝ)^((k:ℝ)-a))) * r^a := by
  intro K
  obtain ⟨H,b,c,he,hf⟩ := hf
  have hD' : 0 < D := by rw [hD]; positivity
  have h₀ : 0 < A*M*D^2*diskArea/(R/2)^a := by have := diskArea_pos; positivity
  have h₁ := cost_pos a hA hC hD' hD'
  have h₂ : 0 < 2^k*cost a A C D B := by have := cost_pos a hA hC hD' hB; positivity
  have ht (t : ℝ) (ht : t ≤ R) : Metric.closedBall x (D*t) ⊆ Metric.closedBall x (D*R) :=
    Metric.closedBall_subset_closedBall (by gcongr)
  have hx : Metric.closedBall x (l.length*r) ⊆ U := by
    apply Subset.trans _ hs
    apply Metric.closedBall_subset_closedBall
    rw [hk,hD]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hr.2),
      mul_pos hB hR, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hR.le]
  rw [← Real.norm_of_nonneg (P.mass_pos hi hB hl).le,← norm_mul]
  refine all_scales ha' hr (baseCost_pos k a hA hB hC hD' hM hR) ?_ ?_ ?_
    (P.mixed_limit hU hu.continuousOn hi hB hl hr.1 hh hx)
  · intro t h
    have hd : B*t+k*r ≤ D*t := by
      rw [hD]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (show 0 ≤ 2*t-r by linarith [h.1,hr.2])]
    refine (P.initial_bound hU hu hr.1 hh hk hA hD' hp ((ht _ h.2).trans hs)
      hd ha hR h.1 hM (fun z hz ↦ hb z (ht _ h.2 hz))).trans ?_
    have := hr.1
    have := (half_pos hR).trans_le h.1
    exact mul_le_mul_of_nonneg_right (by unfold baseCost; linarith) (by positivity)
  · intro t h
    have ht' := hr.1.trans_le h.1
    have hd : B*t+k*r ≤ D*t := by
      rw [hD]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (show 0 ≤ 2*t-r by linarith [h.1])]
    refine (P.coarse_increment he hU hu hB hl hi ht' hr.1 hh hn hk hA hD' hp
      ((ht _ h.2).trans hs) hd (hb := hf _ ⟨mul_pos hD' ht',by gcongr; exact h.2⟩)).trans ?_
    have := hr.1
    exact mul_le_mul_of_nonneg_right (by unfold baseCost; linarith) (by positivity)
  · intro t h
    have hd : B*t+k*r ≤ D*r := by
      rw [hD]
      nlinarith [mul_le_mul_of_nonneg_left h.2 hB.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hr.1.le]
    refine (P.fine_increment he hU hu hB hl hi h.1 hr.1 hh hn hk hA hD' hp
      ((ht _ hr.2).trans hs) hd (hb := hf _ ⟨mul_pos hD' hr.1,by gcongr; exact hr.2⟩)
        hC h.2).trans ?_
    have := hr.1
    have := h.1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold baseCost; linarith) h.1.le) (by positivity)

/-- The frozen equation holds at every nearby center with one scale
and one error constant. The elliptic metric is allowed to move. -/
private def FrozenNear (u : Plane → ℝ) (F : Plane → Plane →L[ℝ] E)
    (p : Plane) (a : ℝ) : Prop :=
  ∃ U ∈ 𝓝 p, IsOpen U ∧ ContDiffOn ℝ 1 u U ∧ ContinuousAt F p ∧
    ∃ B > 0, ∃ C > 0, ∃ R > 0, ∀ᶠ x in 𝓝 p, Injective (F x) ∧
      (∀ z, ‖z‖ ≤ B*‖F x z‖) ∧ FrozenEstimate U u (F x) x a C R

private theorem FrozenNear.differences {F : Plane → Plane →L[ℝ] E} {p : Plane}
    (hf : FrozenNear u F p a) (hk : 0 < k) (ha : 0 < a) (ha' : a < (k:ℝ)) :
    DifferenceBound u p k a := by
  obtain ⟨U,hp,hU,hu,hF,B,hB,C,hC,r₀,hr₀,h⟩ := hf
  have ⟨hi,hl,_⟩ := h.self_of_nhds
  obtain ⟨P⟩ := profiles_exist
  obtain ⟨A,hA,hb⟩ := P.bounds_near (F p) k hB
  obtain ⟨m,hm,hm'⟩ := P.mass_lower_near hi hB hl
  let M := ‖u p‖ + 1
  let D := B + 2*(k:ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hp ((hu.continuousOn.continuousAt hp).norm.eventually
      (gt_mem_nhds (show ‖u p‖ < M by unfold M; linarith))))
  let R := min (s/2) r₀ / D
  have hR : 0 < R := by unfold R; positivity
  have he : D*R = min (s/2) r₀ := mul_div_cancel₀ _ hD.ne'
  let K := baseCost k a A B C D M R
  have hK : 0 < K := baseCost_pos k a hA hB hC hD hM hR
  have hd := sub_pos.mpr (Real.rpow_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num) (sub_pos.mpr ha'))
  refine ⟨(2*K+K/(1-(1/2:ℝ)^((k:ℝ)-a)))/m,by positivity,R,hR,?_⟩
  filter_upwards [h,hF.eventually hb,hF.eventually hm',
    Metric.closedBall_mem_nhds p (half_pos hs)] with x hx hbx hmx hxp
  intro r hr l he' hh
  have hsub : Metric.closedBall x (D*R) ⊆ Metric.closedBall p s := by
    intro y hy
    rw [Metric.mem_closedBall] at hxp hy ⊢
    linarith [dist_triangle y x p,hy.trans (he.le.trans (min_le_left _ _))]
  obtain ⟨hi,hl,H,b,c,hg,hE⟩ := hx
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  refine (mul_le_mul_of_nonneg_right (hmx hl) (norm_nonneg _)).trans ?_
  apply P.difference_bound hU hu hB hl hi hk ha ha' hA hC (hbx hl) hM hR rfl
    (fun _ hy ↦ (hs' (hsub hy)).1) (fun _ hy ↦ le_of_lt (hs' (hsub hy)).2) _ hr he' hh
  exact ⟨H,b,c,hg,fun t ht ↦ hE t ⟨ht.1,ht.2.trans (he.le.trans (min_le_right _ _))⟩⟩

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
