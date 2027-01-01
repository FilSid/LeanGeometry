module

import LeanGeometry.Ilmanen1995.ExcisedSliceAdjustments
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Both compact excised surfaces at the radii of the same adjustment -/

namespace LeanGeometryTests.IlmanenExcisedSliceAdjustments

open LeanGeometry.Ilmanen1995
open Filter Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M L N E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [LindelofSpace M]
    [IsManifold IP ∞ M] [TopologicalSpace L] [ChartedSpace Plane L] [LindelofSpace L]
    [IsManifold IP ∞ L] [TopologicalSpace N] [ChartedSpace Plane N]
    [T2Space N] [IsManifold IP ∞ N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {a b : ℝ}

-- Apply the two regularity conclusions to independent proper maps, keeping
-- the adjustment on the original reference manifold and all of Q.
example {κ : ℝ} (hκ : 0 < κ) [LindelofSpace N] [ProperSpace E]
    {Q Z : Set E} {cap : E → ℝ} {δ : ℝ}
    (H : ExcisedSliceBuffer Q cap Z a b δ) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ Qᶜ → IsCompact (G ⁻¹' K)) :
    ∃ ζ ρ η : ℝ, 0 < ζ ∧ ρ ∈ Ioc 0 (1 / 2) ∧ 0 < η ∧
      ∀ V : Opens N, (∀ x, dist (G x) 0 ∈ Icc a b → x ∈ V) →
      (∀ q ∈ Z, ∀ x, dist (G x) q ∈ Icc (δ / 2) δ → x ∈ V) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ζ) →
      ∀ {ι : Type} (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        (∀ i ∈ t, 0 ≤ s i) → (∑ i ∈ t, 2 * s i) < η →
        (∀ (γ : ℝ → N) (p : ℝ), ContMDiffAt IR IP ∞ γ p → γ p ∈ V →
          (∀ i ∈ t, F (γ p) ∉ closedBall (c i) (s i)) →
          ‖deriv (F ∘ γ) p - deriv (G ∘ γ) p‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) p‖) →
        ∀ X : M → E, ContMDiff IP 𝓘(ℝ, E) ∞ X → IsProperMap X →
        ∀ Y : L → E, ContMDiff IP 𝓘(ℝ, E) ∞ Y → IsProperMap Y →
        ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
          IsRegularSeamFreeSphere X Y t c s 0 R ∧
          (∀ q ∈ Z, IsRegularSeamFreeSphere X Y t c s q (r q)) ∧
          ∃ (P : CompactSmoothSubsurface M ∞) (T : CompactSmoothSubsurface L ∞),
            P.carrier \ P.ambientBoundary = X ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ∧
            T.carrier \ T.ambientBoundary = Y ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ∧
            ∃ e : Diffeomorph IP IP N N ∞,
              (∀ x ∉ V, e x = x ∧ e.symm x = x) ∧
              HasSmallSupportedHomotopy e V G κ ∧
              (∀ x ∈ V, F (e x) ∈ (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) ↔
                G x ∈ (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q))) ∧
              ∀ x ∈ V, F (e x) ∈ (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ↔
                G x ∈ (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) := by
  obtain ⟨ζ,ρ,η,hζ,hρ,hη,h⟩ :=
    H.exists_small_supported_slice_adjustments (M := M) (L := L) hG hproper hκ
  refine ⟨ζ,ρ,η,hζ,hρ,hη,?_⟩
  intro V hVo hVi F hF hclose ι t c s hs hsum hvel X hX hpX Y hY hpY
  obtain ⟨R,hR,r,hr,ho,hi,e,hfix,hhom,hclosed,hcut⟩ :=
    h V hVo hVi F hF hclose t c s hs hsum hvel X hX Y hY
  refine ⟨R,hR,r,hr,ho,hi,?_⟩
  let u := H.finite.toFinset
  have hu : (u : Set E) = Z := H.finite.coe_toFinset
  have hsmall (q) (hq : q ∈ Q) : closedBall q (r q) ⊆ closedBall q (4 * δ) :=
    closedBall_subset_closedBall (by linarith only [H.width_pos,(hr q hq).2])
  have hdis : (u : Set E).PairwiseDisjoint (fun q ↦ closedBall q (r q)) := by
    rw [hu]
    exact H.disjoint.mono_on fun q hq ↦ hsmall q (H.subset hq)
  have huZ (q) (hq : q ∈ u) : q ∈ Z := hu ▸ (show q ∈ (u : Set E) from hq)
  have hpos (q) (hq : q ∈ u) := (half_pos H.width_pos).trans (hr q (H.subset (huZ q hq))).1
  have hins (q) (hq : q ∈ u) : closedBall q (r q) ⊆ ball 0 R :=
    (hsmall q (H.subset (huZ q hq))).trans
      ((H.inside q (huZ q hq)).trans (ball_subset_ball hR.1.le))
  obtain ⟨P,_,hP⟩ := exists_compactSmoothSubsurface_of_regular_excisedSlice hX hpX u
    (H.a_pos.trans hR.1) hpos hins hdis ho.material (fun q hq ↦ (hi q (huZ q hq)).material)
  obtain ⟨T,_,hT⟩ := exists_compactSmoothSubsurface_of_regular_excisedSlice hY hpY u
    (H.a_pos.trans hR.1) hpos hins hdis ho.limit (fun q hq ↦ (hi q (huZ q hq)).limit)
  have heq := H.sdiff_biUnion (ball_subset_closedBall.trans (closedBall_subset_closedBall hR.2.le))
    hsmall
  rw [hu,← heq] at hP hT
  exact ⟨P,T,hP,hT,e,hfix,hhom,hclosed,hcut⟩

assert_no_sorry ExcisedSliceBuffer.exists_small_supported_slice_adjustments
assert_no_sorry ExcisedSliceBuffer.exists_supported_slice_adjustments
assert_no_sorry ExcisedSliceBuffer.exists_excised_slice_adjustments

end LeanGeometryTests.IlmanenExcisedSliceAdjustments
