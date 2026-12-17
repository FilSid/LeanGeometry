module

import LeanGeometry.GMT.QValued.DLSLineRigidity
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedLineRigidity
open LeanGeometry.QValued InnerProductSpace TopologicalSpace Set
attribute [local instance] matchingMetric

variable {n Q : ℕ} [NeZero n] [NeZero Q] {Ω : Opens (Source 1)}
  {f : Source 1 → Sym (Source n) Q}

example (h : IsDLSCenteredMinimizer Ω f) {x : Source 1} (hx : x ∈ (Ω : Set (Source 1))) :
    f x ≠ Sym.replicate Q (0 : Source n) :=
  h.no_line_zero hx

example (hΩ : IsPreconnected (Ω : Set (Source 1)))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) :
    (∃ ζ : Source 1 → Source n, HarmonicOnNhd ζ (Ω : Set (Source 1)) ∧
      ∀ y ∈ (Ω : Set (Source 1)), f y = Sym.replicate Q (ζ y)) ∨
    dlsFullMultiplicity Ω f = ∅ :=
  dls_proposition_3_22_line hΩ hmin hc

assert_no_sorry LeanGeometry.QValued.IsDLSCenteredMinimizer.no_line_zero
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_22_line

end LeanGeometryTests.QValuedLineRigidity
