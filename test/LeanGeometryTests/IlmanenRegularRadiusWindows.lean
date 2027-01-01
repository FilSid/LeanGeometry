module

import LeanGeometry.Ilmanen1995.RegularRadiusWindows
import LeanGeometry.Ilmanen1995.ExcisedSliceTransversality
import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import Mathlib.Tactic.Choose
import Mathlib.Util.AssertNoSorry

/-! # Choose the regular intervals before the material slice and the seam balls -/

namespace LeanGeometryTests.IlmanenRegularRadiusWindows

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M N E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {y : E} {a b u v δ : ℝ}

example [LindelofSpace N] [IsManifold IP ∞ N] (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (ha : 0 ≤ a) (hab : a < b) (hK : IsCompact (G ⁻¹' {z | dist z y ∈ Icc a b})) :
    ∃ u v, IsRegularRadiusWindow G y a b u v :=
  exists_regular_radius_window hG y ha hab hK

example [IsManifold IP ∞ N] (H : IsRegularRadiusWindow G y a b u v)
    (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G) :
    ∃ t : Finset (OpenPartialHomeomorph N Plane),
      G ⁻¹' {z | dist z y ∈ Icc u v} ⊆ ⋃ e ∈ t, e.source ∧
      ∀ e ∈ t, ContMDiffOn IP IP ∞ e e.source ∧ ContMDiffOn IP IP ∞ e.symm e.target ∧
        ∀ z ∈ e.target, dist (G (e.symm z)) y ^ 2 = z.1 ∧
          fderiv ℝ (fun w ↦ dist (G (e.symm w)) y ^ 2) z (1, 0) = 1 :=
  H.exists_finite_product_charts hG

variable [LindelofSpace M] [IsManifold IP ∞ M]

-- No new regularity argument on the limit is needed after fixing a window.
private theorem pick_in_window {F : M → E} {η : ℝ}
    (H : IsRegularRadiusWindow G y a b u v) (ha : 0 ≤ a) (hlen : η < v - u)
    (hF : ContMDiff IP 𝓘(ℝ, E) ∞ F) (t : Finset ι) (c : ι → E) (s : ι → ℝ)
    (hs : ∀ i ∈ t, 0 ≤ s i) (hsum : ∑ i ∈ t, 2 * s i < η) :
    ∃ r ∈ Ioo u v, IsRegularSeamFreeSphere F G t c s y r := by
  have hF₂ : ContMDiff IP 𝓘(ℝ, E) 2 F := hF.of_le (by simp)
  obtain ⟨r, hr, hd, hreg, _⟩ := exists_regular_radius_avoiding_closedBalls hF₂ hF₂
    y t c s (ha.trans H.left.le) hs (hsum.trans hlen)
  exact ⟨r, hr, hd, hreg, H.regular r (Ioo_subset_Icc_self hr)⟩

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ cap : E → ℝ} {Q Z : Set E}

example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) (H : ExcisedSliceBuffer Q cap Z a b δ) :
    ∃ (u v : ℝ) (l h : E → ℝ) (η : ℝ), 0 < η ∧ η < v - u ∧
      IsRegularRadiusWindow D.atlas.immersion 0 a b u v ∧
      (∀ q ∈ Z, η < h q - l q ∧
        IsRegularRadiusWindow D.atlas.immersion q (δ / 2) δ (l q) (h q)) ∧
      ∀ (n : ℕ), ContMDiff IP 𝓘(ℝ, E) ∞ (S (D.diag n)).position →
      ∀ (t : Finset ι) (c : ι → E) (s : ι → ℝ), (∀ i ∈ t, 0 ≤ s i) →
        ∑ i ∈ t, 2 * s i < η →
        ∃ R ∈ Ioo u v, ∃ r : E → ℝ,
          IsRegularSeamFreeSphere (S (D.diag n)).position D.atlas.immersion t c s 0 R ∧
          ∀ q ∈ Z, r q ∈ Ioo (l q) (h q) ∧
            IsRegularSeamFreeSphere (S (D.diag n)).position D.atlas.immersion t c s q (r q) := by
  obtain ⟨u, v, l, h, η, hη, hlen, hout, hin⟩ :=
    H.exists_regular_radius_windows D.atlas.contMDiff_immersion D.isCompact_preimage
  refine ⟨u, v, l, h, η, hη, hlen, hout, hin, ?_⟩
  intro n hF t c s hs hsum
  obtain ⟨R, hR, hcut⟩ := pick_in_window hout H.a_pos.le hlen hF t c s hs hsum
  choose! r hr hcuts using fun q hq ↦ pick_in_window (hin q hq).2 (half_pos H.width_pos).le
    (hin q hq).1 hF t c s hs hsum
  exact ⟨R, hR, r, hcut, fun q hq ↦ ⟨hr q hq, hcuts q hq⟩⟩

assert_no_sorry IsRegularRadiusWindow
assert_no_sorry IsRegularRadiusWindow.exists_finite_product_charts
assert_no_sorry exists_regular_radius_window
assert_no_sorry ExcisedSliceBuffer.exists_regular_radius_windows

end LeanGeometryTests.IlmanenRegularRadiusWindows
