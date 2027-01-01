module

import LeanGeometry.Ilmanen1995.AtlasNearestPoint
import LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
import Mathlib.Util.AssertNoSorry

/-! # Two prescribed sheets near a common atlas point -/

namespace LeanGeometryTests.IlmanenAtlasNearestPoint

open LeanGeometry.Ilmanen1995 Filter Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)

example {O₁ O₂ : Set A.manifold} (h₁ : IsOpen O₁) (h₂ : IsOpen O₂)
    {x : A.manifold} (hx : x ∈ O₁ ∩ O₂) :
    ∃ (U V : Set A.manifold) (p q : E → A.manifold) (r : ℝ), 0 < r ∧
      x ∈ U ∩ V ∧ U ⊆ O₁ ∧ V ⊆ O₂ ∧
      EqOn p q (ball (A.immersion x) r) ∧
      ∀ z ∈ ball (A.immersion x) r, p z ∈ U ∩ V ∧
        ∀ w ∈ U ∪ V, w ≠ p z → dist z (A.immersion (p z)) < dist z (A.immersion w) := by
  obtain ⟨U, s, p, _, _, hu, hu₁, hs, hi, _, hp, hl, hn⟩ :=
    A.exists_nearest_projection_on_sheet h₁ hx.1
  obtain ⟨V, t, q, _, _, hv, hv₂, ht, hj, _, hq, hr, hm⟩ :=
    A.exists_nearest_projection_on_sheet h₂ hx.2
  have he := normalRetraction_eventually_eq A hs ht hp hq hl hr
    (fun z hz ↦ ⟨(hn z hz).1, (hn z hz).2.1⟩) (fun z hz ↦ ⟨(hm z hz).1, (hm z hz).2.1⟩)
    hi hj hu hv
  have hst := (hs.inter ht).eventually_mem (show A.immersion x ∈ s ∩ t from
    ⟨hi (mem_image_of_mem _ hu), hj (mem_image_of_mem _ hv)⟩)
  obtain ⟨r, hr, hab⟩ := Metric.eventually_nhds_iff_ball.mp (he.and hst)
  refine ⟨U, V, p, q, r, hr, ⟨hu, hv⟩, hu₁, hv₂, fun z hz ↦ (hab z hz).1, ?_⟩
  intro z hz
  obtain ⟨heq, hzs, hzt⟩ := hab z hz
  have h := hm z hzt
  rw [← heq] at h
  refine ⟨⟨(hn z hzs).1, h.1⟩, ?_⟩
  rintro w (hw | hw)
  · exact (hn z hzs).2.2.1 w hw
  · exact h.2.2.1 w hw

assert_no_sorry EmbeddedShrinkerChartAtlas.normalRetraction_eventually_nearest
assert_no_sorry EmbeddedShrinkerChartAtlas.exists_nearest_projection_on_sheet

end LeanGeometryTests.IlmanenAtlasNearestPoint
