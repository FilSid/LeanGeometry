module

import LeanGeometry.Ilmanen1995.SmoothCollarAdjustment
import Mathlib.Util.AssertNoSorry

/-! # Matching strict sublevels in a product collar -/

namespace LeanGeometryTests.IlmanenSmoothCollarAdjustment

open Set
open scoped ContDiff Manifold

open LeanGeometry.Ilmanen1995

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]

-- A pulled-back level function g need only be strictly increasing inside the collar.
-- Its level c is given by a smooth graph there. Match the entire open sublevel in
-- this collar, with a smooth inverse and both ends fixed for gluing.
example (I : ModelWithCorners ℝ E H) {w : ℝ} (hw : 0 < w) :
    ∃ ε > 0, ∀ (u : M → ℝ) (g : M × ℝ → ℝ) (c : ℝ),
      ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, |u x| < ε) →
      (∀ x, StrictMonoOn (fun t ↦ g (x,t)) (Ioo (-w) w)) → (∀ x, g (x,u x) = c) →
      ∃ e : Diffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (M × ℝ) (M × ℝ) ∞,
        ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ e.symm ∧
        (∀ x, e (x,0) = (x,u x) ∧ e.symm (x,u x) = (x,0)) ∧
        (∀ x t, w ≤ |t| → e (x,t) = (x,t) ∧ e.symm (x,t) = (x,t)) ∧
        BijOn e {p | p.2 ∈ Ioo (-w) w ∧ p.2 < 0} {p | p.2 ∈ Ioo (-w) w ∧ g p < c} ∧
        (∀ x t, t ∈ Ioo (-w) w → ((e.symm (x,t)).2 < 0 ↔ g (x,t) < c)) := by
  obtain ⟨δ,hδ,h⟩ := exists_smoothCollarAdjustment (M := M) I hw
  refine ⟨min δ w,lt_min hδ hw,?_⟩
  intro u g c hu hsmall hg hroot
  obtain ⟨e,hfst,hm,hmid,hfixed,hsub,hinv⟩ := h u hu fun x ↦ (lt_min_iff.mp (hsmall x)).1
  have hlevel (x : M) (t : ℝ) (ht : t ∈ Ioo (-w) w) : g (x,t) < c ↔ t < u x := by
    rw [← hroot x]
    exact (hg x).lt_iff_lt ht (abs_lt.mp (lt_min_iff.mp (hsmall x)).2)
  have hstrip (x : M) (t : ℝ) : (e (x,t)).2 ∈ Ioo (-w) w ↔ t ∈ Ioo (-w) w := by
    have hlo := (hm x).lt_iff_lt (a := -w) (b := t)
    have hhi := (hm x).lt_iff_lt (a := t) (b := w)
    rw [(hfixed x (-w) (by rw [abs_neg,abs_of_pos hw])).1] at hlo
    rw [(hfixed x w (le_abs_self _)).1] at hhi
    exact and_congr hlo hhi
  have hmatch (x : M) (t : ℝ) : ((e (x,t)).2 ∈ Ioo (-w) w ∧ g (e (x,t)) < c) ↔
      t ∈ Ioo (-w) w ∧ t < 0 := by
    rw [← hstrip x t]
    apply and_congr_right
    intro ht
    have he : e (x,t) = (x,(e (x,t)).2) := Prod.ext (hfst _ _) rfl
    exact (by rw [he] : g (e (x,t)) < c ↔ g (x,(e (x,t)).2) < c).trans
      ((hlevel _ _ ht).trans (hsub _ _))
  refine ⟨e,e.symm.contMDiff,?_,hfixed,?_,fun x t ht ↦ (hinv x t).trans (hlevel x t ht).symm⟩
  · intro x
    have he : e (x,0) = (x,u x) := by
      rw [hmid x 0 (by rw [abs_zero]; exact (half_pos hw).le),zero_add]
    exact ⟨he,by rw [← he,e.symm_apply_apply]⟩
  · refine ⟨fun p hp ↦ (hmatch p.1 p.2).mpr hp,e.injective.injOn,?_⟩
    intro p hp
    refine ⟨e.symm p,(hmatch (e.symm p).1 (e.symm p).2).mp ?_,e.apply_symm_apply p⟩
    rw [Prod.mk.eta,e.apply_symm_apply]
    exact hp

assert_no_sorry exists_smoothCollarAdjustment

end LeanGeometryTests.IlmanenSmoothCollarAdjustment
