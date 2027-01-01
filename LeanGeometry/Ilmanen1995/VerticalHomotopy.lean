module

public import LeanGeometry.Ilmanen1995.SupportedHomotopy
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Convex.Basic

/-! # Deforming a vertical collar adjustment

The homotopy interpolates heights in a fixed collar. The modification has
compact support strictly inside the chart, so it extends by the identity.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

/-- Transplant the straight homotopy in each vertical interval. The hypothesis
on the base coordinate prevents twisting of the collar. -/
public theorem HasSupportedHomotopy.of_vertical
    {M N : Type*} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace N] [T2Space N]
    (C : OpenPartialHomeomorph (M × ℝ) N) {a b : ℝ}
    (hsub : univ ×ˢ Icc a b ⊆ C.source)
    {e : M × ℝ → M × ℝ} (hc : Continuous e) (hi : Injective e)
    (hfst : ∀ x t, (e (x, t)).1 = x)
    (he : ∀ z ∉ univ ×ˢ Icc a b, e z = z) {Φ : N → N}
    (hΦ : ∀ x ∈ C.source, Φ (C x) = C (e x))
    (hfix : ∀ y ∉ C '' (univ ×ˢ Icc a b), Φ y = y) :
    HasSupportedHomotopy Φ (C '' (univ ×ˢ Icc a b)) := by
  classical
  let K : Set (M × ℝ) := univ ×ˢ Icc a b
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hclosed : IsClosed (C '' K) :=
    (hK.image_of_continuousOn (C.continuousOn.mono hsub)).isClosed
  have hmaps : MapsTo e K K := by
    intro z hz
    by_contra hn
    exact hn ((hi (he _ hn)).symm ▸ hz)
  let L (t : unitInterval) (z : M × ℝ) : M × ℝ :=
    (z.1, (1 - (t : ℝ)) * z.2 + (t : ℝ) * (e z).2)
  have hL (t) (z) (hz : z ∈ K) : L t z ∈ K := by
    exact ⟨mem_univ _, convex_Icc a b hz.2 (hmaps hz).2
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)⟩
  have houtside (t) (z) (hz : z ∉ K) : L t z = z := by
    simp only [L, he z hz, sub_mul, one_mul, sub_add_cancel, Prod.mk.eta]
  have hsource (t) (z) (hz : z ∈ C.source) : L t z ∈ C.source := by
    by_cases hk : z ∈ K
    · exact hsub (hL t z hk)
    rwa [houtside t z hk]
  let H (p : unitInterval × N) := if p.2 ∈ C.target then C (L p.1 (C.symm p.2)) else p.2
  have hout (t : unitInterval) (x : N) (hx : x ∉ C '' K) : H (t, x) = x := by
    by_cases ht : x ∈ C.target
    · have hh : C.symm x ∉ K := fun h ↦ hx ⟨_, h, C.right_inv ht⟩
      simp only [H, ite_eq_left ht, houtside t _ hh, C.right_inv ht]
    simp only [H, ite_eq_right ht]
  have hin (t : unitInterval) (z) (hz : z ∈ C.source) : H (t, C z) = C (L t z) := by
    simp only [H, ite_eq_left (C.map_source hz), C.left_inv hz]
  refine ⟨H, ?_, ?_, ?_, hout, ?_⟩
  · refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨t, y⟩
    by_cases hy : y ∈ C.target
    · have hsym : ContinuousAt (fun p : unitInterval × N ↦ C.symm p.2) (t, y) :=
        (C.continuousOn_symm.continuousAt (C.open_target.mem_nhds hy)).comp
          continuous_snd.continuousAt
      have ht : ContinuousAt (fun p : unitInterval × N ↦ (p.1 : ℝ)) (t, y) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      have hcont : ContinuousAt (fun p : unitInterval × N ↦ L p.1 (C.symm p.2)) (t, y) :=
        hsym.fst.prodMk (((continuousAt_const.sub ht).mul hsym.snd).add
          (ht.mul (hc.continuousAt.comp hsym).snd))
      apply ((C.continuousOn.continuousAt (C.open_source.mem_nhds
        (hsource t _ (C.map_target hy)))).comp_of_eq hcont rfl).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (C.open_target.eventually_mem hy)]
        with p hp
      exact ite_eq_left hp
    have hnot : y ∉ C '' K := fun h ↦ hy (C.mapsTo.image_subset (image_mono hsub h))
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (hclosed.isOpen_compl.eventually_mem hnot)]
      with p hp using hout p.1 p.2 hp
  · intro y
    by_cases hy : y ∈ C '' K
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hin _ _ (hsub hz)]
      simp [L]
    exact hout 0 y hy
  · intro y
    by_cases hy : y ∈ C '' K
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hin _ _ (hsub hz), hΦ _ (hsub hz)]
      have h : L 1 z = e z := Prod.ext (hfst z.1 z.2).symm (by simp [L])
      rw [h]
    exact (hout 1 y hy).trans (hfix y hy).symm
  · rintro t _ ⟨z, hz, rfl⟩
    rw [hin _ _ (hsub hz)]
    exact mem_image_of_mem _ (hL _ _ hz)

end LeanGeometry.Ilmanen1995
