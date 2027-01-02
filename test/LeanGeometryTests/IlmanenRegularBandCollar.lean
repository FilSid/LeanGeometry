module

import LeanGeometry.Ilmanen1995.RegularBandCollar
import Mathlib.Util.AssertNoSorry

/-! # Coverage of a full regular radial band -/

namespace LeanGeometryTests.IlmanenRegularBandCollar

open LeanGeometry.Ilmanen1995 Filter Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IL" => 𝓘(ℝ, Fin 1 → ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {N E : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [T2Space N]
    [IsManifold IP ∞ N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {y : E} {a b u v r w : ℝ}

example (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) (hw : 0 < w) (hl : u ^ 2 ≤ r ^ 2 - w) (hr : r ^ 2 + w ≤ v ^ 2) :
    let B := {x : N // dist (G x) y ^ 2 = r ^ 2}
    {z : N | |dist (G z) y ^ 2 - r ^ 2| < w} = ∅ ∨
      ∃ _ : ChartedSpace (Fin 1 → ℝ) B, CompactSpace B ∧ IsManifold IL ∞ B ∧
        ∃ C : PartialDiffeomorph ((IL).prod IR) IP (B × ℝ) N ∞,
          C.source = univ ×ˢ Ioo (-w) w ∧
          C.target = {z | |dist (G z) y ^ 2 - r ^ 2| < w} ∧
          (∀ x : B, C (x, 0) = x.val) ∧
          (∀ x t, |t| < w → dist (G (C (x, t))) y ^ 2 = r ^ 2 + t) ∧
          ContMDiff ((IL).prod IR) IP ∞ C ∧
          ∀ J ⊆ Ioo (-w) w, C '' (univ ×ˢ J) = {z | dist (G z) y ^ 2 - r ^ 2 ∈ J} :=
  H.exists_band_collar_of_le hG hu hw hl hr

-- Every point in the smaller closed band has a unique point of departure on
-- the central level. The statement is vacuous if the band was empty.
example (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) (hr : r ∈ Ioo u v) :
    let B := {x : N // dist (G x) y ^ 2 = r ^ 2}
    ∃ w > 0, ∃ C : B × ℝ → N, (∀ x : B, C (x, 0) = x.val) ∧
      ∀ z, |dist (G z) y ^ 2 - r ^ 2| ≤ w →
        ∃! x : B, C (x, dist (G z) y ^ 2 - r ^ 2) = z := by
  intro B
  obtain ⟨w, hw, _, _, hc⟩ := H.exists_band_collar hG hu hr
  refine ⟨w / 2, half_pos hw, ?_⟩
  rcases hc with hem | ⟨_, _, _, C, hsource, _, hzero, hcoord, _, himage⟩
  · refine ⟨fun p ↦ p.1.val, fun _ ↦ rfl, ?_⟩
    intro z hz
    exact (Set.notMem_empty z (hem ▸ (show z ∈ {z | |dist (G z) y ^ 2 - r ^ 2| < w}
      from hz.trans_lt (half_lt_self hw)))).elim
  refine ⟨C, hzero, ?_⟩
  intro z hz
  have ht := abs_lt.mp (hz.trans_lt (half_lt_self hw))
  have hmem : z ∈ C '' (univ ×ˢ Ioo (-w) w) := by
    rw [himage _ (Subset.refl _)]
    exact ht
  obtain ⟨⟨x, t⟩, hx, rfl⟩ := hmem
  rw [hcoord x t (abs_lt.mpr hx.2), add_sub_cancel_left]
  refine ⟨x, rfl, fun x' hx' ↦ ?_⟩
  exact congrArg Prod.fst (C.toPartialEquiv.injOn
    (show (x', t) ∈ C.source from hsource.ge ⟨mem_univ _, hx.2⟩) (hsource.ge hx) hx')

assert_no_sorry IsRegularRadiusWindow.exists_band_collar_of_le
assert_no_sorry IsRegularRadiusWindow.exists_band_collar

end LeanGeometryTests.IlmanenRegularBandCollar
