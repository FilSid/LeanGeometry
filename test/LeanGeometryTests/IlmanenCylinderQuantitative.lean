module

import LeanGeometry.Ilmanen1995.CylinderQuantitative
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

namespace LeanGeometryTests.IlmanenCylinderQuantitative

open LeanGeometry.Ilmanen1995
open ShrinkingCylinder Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "coeff" => ((3 + 8192 * 4) * 67108864 : ℝ)

private theorem reference_support : (limitMass (-1)).support = cylinder (radius 0) := by
  apply Subset.antisymm
  · rw [reference,slices_eq (by norm_num)]
    exact Measure.support_restrict_subset.trans
      (inter_subset_left.trans (closed_cylinder _).closure_subset)
  rw [← range_slice (radius_pos zero_lt_one)]
  rintro _ ⟨p,rfl⟩
  exact mem_support p

private theorem actual_cap_graph (k : ℕ → ℝ) (hk : ∀ n, 0 < k n) (hz : Tendsto k atTop (𝓝 0)) :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (p : M) (ε : ℝ), StrictMono j ∧
      Tendsto t atTop (𝓝 (-1)) ∧ ε ∈ Ioc 0 (windowTolerance 8) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ s ∈ Ioo (r/4) (r/2),
        ∃ (L : Submodule ℝ E) (H : L → E) (Ω : Set L),
          Module.finrank ℝ L = 2 ∧ IsOpen Ω ∧ Convex ℝ Ω ∧ ContDiffOn ℝ ∞ H Ω ∧
          (fun a : L ↦ flow (0,p) + (a : E) + H a) '' Ω =
            cylinder (radius 0) ∩ ball (flow (0,p)) (s/819200) ∧
          (⨆ x : Ω, ‖H x‖) / r + (⨆ x : Ω, ‖fderiv ℝ H x‖) +
            r * (⨆ x : Ω, ‖fderiv ℝ H x‖) ^ 2 +
            r * (⨆ x : Ω, ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) x))
              ≤ coeff * ε ^ (1/72:ℝ) ∧
          ∃ (φ : ℕ → ℕ) (u : ℕ → ℝ), StrictMono φ ∧ Tendsto u atTop (𝓝 s) ∧
            ∀ i, let Z := cylinder (Real.sqrt (-2*t (φ i))) ∩ ball (flow (0,p)) (u i)
              Nonempty (↥Z ≃ₜ ↥(ball (0:ℂ) 2)) ∧
              ∀ z ∈ closedBall (flow (0,p)) (u i), ∀ b ∈ Ioc (0:ℝ) (u i),
                (μHE[2] : Measure E).real (Z ∩ ball z b) / (Real.pi*b^2) < 1+windowExcess 8 ε := by
  obtain ⟨_,_,_,_,D,_,htol,h⟩ := quantitative_exhaustion
  obtain ⟨j,t,_,_,_,_,_,_,_,_,hj,ht,_,⟨p,hp⟩,_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := h k hk hz
  refine ⟨j,t,p,_,hj,ht,htol,?_⟩
  filter_upwards [hs p hp,self_mem_nhdsWithin] with r hr hr'
  obtain ⟨s,hs',V,φ,u,U,hφ,hu,hi,_,_,_,he,_,_,hg,_⟩ := hr
  have hs0 : 0 < s := by linarith [show 0 < r from hr',hs'.1]
  have he' : (surfaceVarifoldMass (V 0)).support ∩ ball (flow (0,p)) (s/819200) =
      cylinder (radius 0) ∩ ball (flow (0,p)) (s/819200) := by
    rw [he,← reference_support]
    refine Subset.antisymm
      (inter_subset_inter_left _ (Measure.support_restrict_subset.trans inter_subset_right)) ?_
    intro z hz'
    refine ⟨Measure.interior_inter_support ?_,hz'.2⟩
    rw [isOpen_ball.interior_eq]
    exact ⟨ball_subset_ball (by linarith) hz'.2,hz'.1⟩
  obtain ⟨L,H,Ω,hL,_,_,ho,_,hc,heq,hd,_,_,_,_,_,_,hb⟩ := hg.2.2 0 (flow (0,p))
    (he'.symm ▸ show flow (0,p) ∈ cylinder (radius 0) ∩ ball (flow (0,p)) (s/819200) from
      ⟨reference_support ▸ mem_support p,mem_ball_self (by linarith)⟩)
  refine ⟨s,hs',L,H,Ω,hL,ho,hc,hd,heq.trans he',hb,φ,u,hφ,hu,?_⟩
  intro i Z
  obtain ⟨_,_,_,hdisk,_,harea⟩ := (hi i).2.1.2.2.2.2 0
  rw [(hi i).2.2.2] at hdisk harea
  exact ⟨hdisk,harea⟩

assert_no_sorry HasMarkedGraphDisks.open_components
assert_no_sorry cylinder_cap_preconnected
assert_no_sorry single_cylinder_window
assert_no_sorry quantitative_windows
assert_no_sorry quantitative_exhaustion
assert_no_sorry actual_cap_graph

end LeanGeometryTests.IlmanenCylinderQuantitative
