module

import LeanGeometry.Ilmanen1995.MaterialPathDiameter
import LeanGeometry.Ilmanen1995.AtlasFilledComparison
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenMaterialPathDiameter

open LeanGeometry.Ilmanen1995

open Metric Set
open scoped ContDiff Manifold

assert_no_sorry dist_le_of_speed_off_closedBalls
assert_no_sorry dist_le_of_speed_off_balls
assert_no_sorry dist_le_of_material_path_velocity


variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Finset ι} {c : ι → E} {s : ι → ℝ}

example {f : ℝ → E} {D : ℝ} (hD : 0 ≤ D) (hf : ContinuousOn f (Icc 0 1))
    (hs : ∀ i ∈ t, 0 < s i)
    (hv : ∀ u ∈ Ioo (0 : ℝ) 1, f u ∉ ⋃ i ∈ t, ball (c i) (s i) →
      DifferentiableAt ℝ f u ∧ ‖deriv f u‖ ≤ D) :
    dist (f 0) (f 1) ≤ D + ∑ i ∈ t, 2 * s i := by
  refine dist_le_of_speed_off_balls (c := c) hD hf (fun i hi ↦ (hs i hi).le) ?_
  intro u hu hout
  apply hv u hu
  intro hin
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hin
  exact hout i hi h

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- Use the smoothness and velocity conclusions of `eventually_exists_normal_disk_comparison`
along a short path in its open domain, paying only for balls assigned to that path. -/
theorem materialPathDiameterClient {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
    {F G : N → E} {V : Set N} {ρ d : ℝ} {γ : ℝ → N} {p q : N} {J : Finset ι}
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hV : IsOpen V) (hF : ContMDiffOn IP 𝓘(ℝ, E) ∞ F V)
    (hs : ∀ i ∈ t, 0 ≤ s i)
    (hvel : ∀ α : ℝ → N, ∀ u, ContMDiffAt IR IP ∞ α u → α u ∈ V →
      (∀ i ∈ t, F (α u) ∉ closedBall (c i) (s i)) →
      ‖deriv (F ∘ α) u - deriv (G ∘ α) u‖ ≤ 2 * ρ * ‖deriv (G ∘ α) u‖)
    (hp : γ 0 = p) (hq : γ 1 = q) (hm : MapsTo γ (Icc 0 1) V)
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1, ContMDiffAt IR IP ∞ γ u)
    (hd : 0 ≤ d) (hg : ∀ u ∈ Ioo (0 : ℝ) 1, ‖deriv (G ∘ γ) u‖ ≤ d)
    (hJ : J ⊆ t) (hlocal : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i ∈ t,
      F (γ u) ∈ closedBall (c i) (s i) → i ∈ J) :
    dist (F p) (F q) ≤ 2 * d + ∑ i ∈ J, 2 * s i := by
  have hc : ContinuousOn (F ∘ γ) (Icc 0 1) :=
    hF.continuousOn.comp (fun u hu ↦ (hγ u hu).continuousAt.continuousWithinAt) hm
  rw [← hp, ← hq]
  refine dist_le_of_material_path_velocity (c := c) hρ.2 hd hc
    (fun i hi ↦ hs i (hJ hi)) hg ?_
  intro u hu hout
  have hu' := Ioo_subset_Icc_self hu
  have hfu := (hF.contMDiffAt (hV.mem_nhds (hm hu'))).comp u (hγ u hu')
  refine ⟨(contMDiffAt_iff_contDiffAt.mp hfu).differentiableAt (by decide), ?_⟩
  refine (hvel γ u (hγ u hu') (hm hu') ?_).trans
    (mul_le_mul_of_nonneg_left (hg u hu) (mul_nonneg zero_le_two hρ.1.le))
  exact fun i hi h ↦ hout i (hlocal u hu i hi h) h

assert_no_sorry materialPathDiameterClient

end LeanGeometryTests.IlmanenMaterialPathDiameter
