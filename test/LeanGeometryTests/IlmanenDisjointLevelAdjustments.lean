module

import LeanGeometry.Ilmanen1995.DisjointLevelAdjustments
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Simultaneous adjustment of the actual open excised slices -/

namespace LeanGeometryTests.IlmanenDisjointLevelAdjustments

open LeanGeometry.Ilmanen1995 Metric Set TopologicalSpace
open scoped ContDiff Manifold

variable {P H N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ P H}
    {E : Type*} [NormedAddCommGroup E] {Q Z : Set E} {cap r : E → ℝ} {a b δ R : ℝ}

-- Start with separate comparisons of strict levels and exact levels.
-- Recover the closed inner exclusions and restrict to both open cuts.
example (h : ExcisedSliceBuffer Q cap Z a b δ)
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    (V : Set N) (hV : IsOpen V) (G F : N → E) (hG : Continuous G) (hF : ContinuousOn F V)
    (houterV : ∀ x, dist (G x) 0 ∈ Ioo a b → x ∈ V)
    (hinnerV : ∀ q ∈ Z, ∀ x, dist (G x) q ∈ Ioo (δ / 2) δ → x ∈ V)
    (houter : ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → e x = x) ∧
      ∀ x ∈ V, dist (F (e x)) 0 ^ 2 < R ^ 2 ↔ dist (G x) 0 ^ 2 < R ^ 2)
    (hinner : ∀ q ∈ Z, ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) q ∉ Ioo (δ / 2) δ → e x = x) ∧
      (∀ x ∈ V, dist (F (e x)) q ^ 2 < r q ^ 2 ↔ dist (G x) q ^ 2 < r q ^ 2) ∧
      (∀ x ∈ V, dist (F (e x)) q ^ 2 = r q ^ 2 ↔ dist (G x) q ^ 2 = r q ^ 2)) :
    ∃ U W : Opens N,
      (U : Set N) = V ∩ G ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ∧
      (W : Set N) = V ∩ F ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ∧
      ∃ (Φ : Diffeomorph J J N N ∞) (Ψ : Diffeomorph J J U W ∞),
        (∀ x ∉ V, Φ x = x ∧ Φ.symm x = x) ∧
        (∀ x : U, (Ψ x).val = Φ x) ∧ (∀ x : W, (Ψ.symm x).val = Φ.symm x) := by
  have hR0 := (h.a_pos.trans hR.1).le
  obtain ⟨e,he,ho⟩ := houter
  have hball (x) (hx : x ∈ V) : F (e x) ∈ ball 0 R ↔ G x ∈ ball 0 R := by
    simpa only [mem_ball,sq_lt_sq₀ dist_nonneg hR0] using ho x hx
  have hi (q) (hq : q ∈ Z) : ∃ ψ : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) q ∉ Ioo (δ / 2) δ → ψ x = x) ∧
      ∀ x ∈ V, F (ψ x) ∉ closedBall q (r q) ↔ G x ∉ closedBall q (r q) := by
    obtain ⟨ψ,hψ,hlt,heq⟩ := hinner q hq
    have hr0 := ((half_pos h.width_pos).trans (hr q (h.subset hq)).1).le
    refine ⟨ψ,hψ,fun x hx ↦ not_congr ?_⟩
    simpa only [mem_closedBall,le_iff_lt_or_eq,sq_lt_sq₀ dist_nonneg hr0,
      sq_eq_sq₀ dist_nonneg hr0] using or_congr (hlt x hx) (heq x hx)
  obtain ⟨Φ,hfix,_,_,hcut⟩ := h.exists_diffeomorph_matching_excisedSlice hR hr G F
    houterV hinnerV ⟨e,he,hball⟩ hi
  have hout (x) (hx : x ∉ V) : Φ x = x ∧ Φ.symm x = x :=
    hfix x (fun ht ↦ hx (houterV x ht)) (fun q hq ht ↦ hx (hinnerV q hq x ht))
  let D := ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)
  have hD : IsOpen D := by
    unfold D
    rw [h.sdiff_biUnion (ball_subset_closedBall.trans (closedBall_subset_closedBall hR.2.le))
      (U := fun q ↦ closedBall q (r q))
      (fun q hq ↦ closedBall_subset_closedBall (by linarith only [(hr q hq).2,h.width_pos]))]
    exact isOpen_ball.sdiff (h.finite.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
  let U : Opens N := ⟨V ∩ G ⁻¹' D,hV.inter (hD.preimage hG)⟩
  let W : Opens N := ⟨V ∩ F ⁻¹' D,hF.isOpen_inter_preimage hV hD⟩
  have hm (x : N) : x ∈ U ↔ Φ x ∈ W := by
    change x ∈ V ∧ G x ∈ D ↔ Φ x ∈ V ∧ F (Φ x) ∈ D
    by_cases hx : x ∈ V
    · have hy : Φ x ∈ V := by
        by_contra hn
        have hΦ := (hout _ hn).2.symm.trans (Φ.symm_apply_apply _)
        exact hn (hΦ.symm ▸ hx)
      exact and_congr (iff_of_true hx hy) (hcut x hx).symm
    · rw [(hout x hx).1]
      exact iff_of_false (fun h' ↦ hx h'.1) (fun h' ↦ hx h'.1)
  exact ⟨U,W,rfl,rfl,Φ,Φ.subtype hm,hout,Φ.subtype_apply_coe hm,Φ.subtype_symm_apply_coe hm⟩

-- One supported adjustment must compare both cuts, with the original
-- quantification over all concentration points.
example (h : ExcisedSliceBuffer Q cap Z a b δ)
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    (V : Set N) (G F : N → E)
    (houterV : ∀ x, dist (G x) 0 ∈ Ioo a b → x ∈ V)
    (hinnerV : ∀ q ∈ Z, ∀ x, dist (G x) q ∈ Ioo (δ / 2) δ → x ∈ V)
    (houter : ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → e x = x) ∧
      HasSupportedHomotopy e {x | dist (G x) 0 ∈ Ioo a b} ∧
      (∀ x ∈ V, F (e x) ∈ ball 0 R ↔ G x ∈ ball 0 R) ∧
      ∀ x ∈ V, F (e x) ∈ closedBall 0 R ↔ G x ∈ closedBall 0 R)
    (hinner : ∀ q ∈ Z, ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) q ∉ Ioo (δ / 2) δ → e x = x) ∧
      HasSupportedHomotopy e {x | dist (G x) q ∈ Ioo (δ / 2) δ} ∧
      (∀ x ∈ V, F (e x) ∈ ball q (r q) ↔ G x ∈ ball q (r q)) ∧
      ∀ x ∈ V, F (e x) ∈ closedBall q (r q) ↔ G x ∈ closedBall q (r q)) :
    ∃ Φ : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → (∀ q ∈ Z, dist (G x) q ∉ Ioo (δ / 2) δ) →
        Φ x = x ∧ Φ.symm x = x) ∧
      HasSupportedHomotopy Φ V ∧
      (∀ x ∈ V, F (Φ x) ∈ ball 0 R ↔ G x ∈ ball 0 R) ∧
      (∀ q ∈ Z, ∀ x ∈ V, F (Φ x) ∉ closedBall q (r q) ↔ G x ∉ closedBall q (r q)) ∧
      (∀ x ∈ V, F (Φ x) ∈ ball 0 R \ (⋃ q ∈ Q, closedBall q (r q)) ↔
        G x ∈ ball 0 R \ (⋃ q ∈ Q, closedBall q (r q))) ∧
      ∀ x ∈ V, F (Φ x) ∈ closedBall 0 R \ (⋃ q ∈ Q, ball q (r q)) ↔
        G x ∈ closedBall 0 R \ (⋃ q ∈ Q, ball q (r q)) :=
  h.exists_supported_excisedSlice hR hr G F houterV hinnerV houter hinner

-- The common witness compares the closed-minus-open portion as well.
-- Its inverse has a supported homotopy on the same region.
example (h : ExcisedSliceBuffer Q cap Z a b δ)
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    (V : Set N) (G F : N → E)
    (houterV : ∀ x, dist (G x) 0 ∈ Ioo a b → x ∈ V)
    (hinnerV : ∀ q ∈ Z, ∀ x, dist (G x) q ∈ Ioo (δ / 2) δ → x ∈ V)
    (houter : ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → e x = x) ∧
      HasSupportedHomotopy e {x | dist (G x) 0 ∈ Ioo a b} ∧
      (∀ x ∈ V, F (e x) ∈ ball 0 R ↔ G x ∈ ball 0 R) ∧
      ∀ x ∈ V, F (e x) ∈ closedBall 0 R ↔ G x ∈ closedBall 0 R)
    (hinner : ∀ q ∈ Z, ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) q ∉ Ioo (δ / 2) δ → e x = x) ∧
      HasSupportedHomotopy e {x | dist (G x) q ∈ Ioo (δ / 2) δ} ∧
      (∀ x ∈ V, F (e x) ∈ ball q (r q) ↔ G x ∈ ball q (r q)) ∧
      ∀ x ∈ V, F (e x) ∈ closedBall q (r q) ↔ G x ∈ closedBall q (r q)) :
    ∃ Φ : Diffeomorph J J N N ∞,
      HasSupportedHomotopy Φ V ∧ HasSupportedHomotopy Φ.symm V ∧
      ∀ x ∈ V,
        F (Φ x) ∈ (closedBall 0 R \ (⋃ q ∈ Q, ball q (r q))) \
          (ball 0 R \ (⋃ q ∈ Q, closedBall q (r q))) ↔
        G x ∈ (closedBall 0 R \ (⋃ q ∈ Q, ball q (r q))) \
          (ball 0 R \ (⋃ q ∈ Q, closedBall q (r q))) := by
  obtain ⟨Φ, _, hΦ, _, _, hopen, hclosed⟩ :=
    h.exists_excisedSlice_of_disjoint HasSupportedHomotopy (HasSupportedHomotopy.id ∅)
      (fun hf hsub ↦ hf.mono hsub)
      (fun _ hf hg ↦ (hg.mono subset_union_right).comp (hf.mono subset_union_left))
      hR hr G F houterV hinnerV houter hinner
  refine ⟨Φ, hΦ, hΦ.symm, ?_⟩
  intro x hx
  exact and_congr (hclosed x hx) (not_congr (hopen x hx))

assert_no_sorry ExcisedSliceBuffer.exists_excisedSlice_of_disjoint
assert_no_sorry ExcisedSliceBuffer.exists_supported_excisedSlice

assert_no_sorry exists_diffeomorph_matching_disjoint_sets
assert_no_sorry ExcisedSliceBuffer.exists_diffeomorph_matching_excisedSlice

end LeanGeometryTests.IlmanenDisjointLevelAdjustments
