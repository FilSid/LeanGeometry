module

import LeanGeometry.Ilmanen1995.VerticalHomotopy
import Mathlib.Util.AssertNoSorry

/-! # A compactly supported change of height fixes the outer collar -/

namespace LeanGeometryTests.IlmanenVerticalHomotopy

open LeanGeometry.Ilmanen1995 Set Function

example {M N : Type*} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace N] [T2Space N]
    (C : OpenPartialHomeomorph (M × ℝ) N) {a b : ℝ}
    (hsub : univ ×ˢ Icc a b ⊆ C.source)
    {e : M × ℝ → M × ℝ} (hc : Continuous e) (hi : Injective e)
    (hfst : ∀ x t, (e (x, t)).1 = x)
    (he : ∀ z ∉ univ ×ˢ Icc a b, e z = z) {Φ : N → N}
    (hΦ : ∀ x ∈ C.source, Φ (C x) = C (e x))
    (hfix : ∀ y ∉ C '' (univ ×ˢ Icc a b), Φ y = y) :
    ∃ F : unitInterval × N → N, Continuous F ∧ (∀ y, F (0, y) = y) ∧
      (∀ y, F (1, y) = Φ y) ∧ ∀ z ∈ C.source, z.2 ∉ Icc a b → ∀ t, F (t, C z) = C z := by
  obtain ⟨F, h, h0, h1, hf, _⟩ := HasSupportedHomotopy.of_vertical C hsub hc hi hfst he hΦ hfix
  refine ⟨F, h, h0, h1, ?_⟩
  intro z hz hout t
  apply hf
  rintro ⟨p, hp, heq⟩
  exact hout (C.injOn (hsub hp) hz heq ▸ hp.2)

assert_no_sorry HasSupportedHomotopy.of_vertical

end LeanGeometryTests.IlmanenVerticalHomotopy
