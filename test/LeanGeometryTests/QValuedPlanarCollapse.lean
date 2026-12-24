module

import LeanGeometry.GMT.QValued.DLSPlanarCollapse
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedPlanarCollapse
open LeanGeometry.QValued MeasureTheory Filter Metric Set Topology TopologicalSpace Bornology
open scoped ENNReal NNReal RealInnerProductSpace
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))


variable {x y : Source m} {r R α : ℝ}


example [NeZero m] [NeZero Q] (hΩ : IsPreconnected (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω)
    (h : ∃ y ∈ (Ω : Set (Source m)), y ∉ dlsFullMultiplicity Ω f) :
    IsDLSCenteredMinimizer Ω (centeredSheets ∘ f) := by
  rcases dls_full_multiplicity_reduction hΩ hmin hc with ⟨ζ,_,he⟩|⟨_,_,hh⟩
  · obtain ⟨y,hy,hy'⟩ := h
    exact (hy' ⟨hy,ζ y,he y hy⟩).elim
  exact hh

example [NeZero Q] [NeZero n] {u : Source 2 → Sym (Source n) Q}
    {U : Opens (Source 2)} (hΩ : IsPreconnected (U : Set (Source 2)))
    (hmin : IsDirMinimizing U u) (hc : ContinuousOn u U)
    (h : ∃ y ∈ (U : Set (Source 2)), 1 < dlsSupportCard (u y))
    (K : Set (Source 2)) (hK : IsCompact K) (hs : K ⊆ (U : Set (Source 2))) :
    (K ∩ dlsFullMultiplicity U u).Finite := by
  rcases dls_proposition_3_22_planar hΩ hmin hc with ⟨ζ,_,he⟩|⟨_,_,_,hh⟩
  · obtain ⟨y,hy,hy'⟩ := h
    exact (hy'.not_ge ((dlsSupportCard_le_one_iff _).mpr ⟨ζ y,he y hy⟩)).elim
  exact hh K hK hs

example [NeZero Q] [NeZero n] {u : Source 2 → Sym (Source n) Q}
    {U : Opens (Source 2)} (h : IsDLSCenteredMinimizer U u)
    {x : Source 2} (hx : x ∈ (U : Set (Source 2))) :
    ∀ᶠ y in 𝓝[≠] x, u y ≠ Sym.replicate Q 0 := h.isolated_planar hx

assert_no_sorry LeanGeometry.QValued.dls_locally_finite_of_eventually
assert_no_sorry LeanGeometry.QValued.IsDLSCenteredMinimizer.isolated_planar
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_22_planar
assert_no_sorry LeanGeometry.QValued.dlsFullMultiplicity
assert_no_sorry LeanGeometry.QValued.dls_mem_fullMultiplicity_iff
assert_no_sorry LeanGeometry.QValued.dls_fullMultiplicity_closed
assert_no_sorry LeanGeometry.QValued.IsDLSCenteredMinimizer
assert_no_sorry LeanGeometry.QValued.sheetBarycenter_dilate
assert_no_sorry LeanGeometry.QValued.sheetBarycenter_lipschitz
assert_no_sorry LeanGeometry.QValued.centeredSheets_lipschitz
assert_no_sorry LeanGeometry.QValued.centeredSheets_eq_zero_iff
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.centered_ball
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.harmonic_barycenter
assert_no_sorry LeanGeometry.QValued.dls_full_multiplicity_reduction
assert_no_sorry LeanGeometry.QValued.dls_blowup_centered
assert_no_sorry LeanGeometry.QValued.dls_blowup_zero_limit
assert_no_sorry LeanGeometry.QValued.HasDLSBlowupLimit.unit_zero
assert_no_sorry LeanGeometry.QValued.IsDLSCenteredMinimizer.blowup
assert_no_sorry LeanGeometry.QValued.IsDLSTangent.tangent_at_unit_zero

end LeanGeometryTests.QValuedPlanarCollapse
