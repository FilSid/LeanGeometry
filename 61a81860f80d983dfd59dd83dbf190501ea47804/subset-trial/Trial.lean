module

public import LeanGeometry.GMT.Rectifiable.Surface
import LeanGeometry.GMT.Rectifiable.SurfacePatches

/-! # Restriction of strong surface tangents and rectifiability -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E}

/-- Shrinking a carrier preserves every strong tangent plane at the same base point. -/
public theorem HasStrongSurfaceTangent.mono {x : E} {P : SurfacePlane E}
    (ht : HasStrongSurfaceTangent A x P) (hBA : B ⊆ A) :
    HasStrongSurfaceTangent B x P :=
  fun ε hε ↦ (ht ε hε).mono fun _ hz hzB ↦ hz (hBA hzB)

variable [MeasurableSpace E] [BorelSpace E]

/-- Strong tangency almost everywhere on the ambient carrier suffices for
rectifiability of any measurable subset. The carrier itself may be nonmeasurable. -/
public theorem isCountablySurfaceRectifiable_subset_of_ae_strong_tangent
    (hBA : B ⊆ A) (hB : MeasurableSet B)
    (ht : ∀ᵐ x ∂(μHE[2] : Measure E).restrict A, ∃ P, HasStrongSurfaceTangent A x P) :
    IsCountablySurfaceRectifiable B := by
  obtain ⟨N, hbad, hN, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp ht)
  rw [Measure.restrict_apply hN] at hzero
  have hgood : ∀ x ∈ B \ N, ∃ P, HasStrongSurfaceTangent (B \ N) x P := by
    intro x hx
    have hxA : ∃ P, HasStrongSurfaceTangent A x P := by
      by_contra h
      exact hx.2 (hbad h)
    obtain ⟨P, hP⟩ := hxA
    exact ⟨P, hP.mono (sdiff_subset.trans hBA)⟩
  obtain ⟨ι, hι, D, f, K, hLip, hcover⟩ :=
    isCountablySurfaceRectifiable_of_strong_tangent (hB.diff hN) hgood
  refine ⟨ι, hι, D, f, K, hLip, measure_mono_null ?_ (measure_union_null hzero hcover)⟩
  intro x hx
  by_cases hn : x ∈ N
  · exact Or.inl ⟨hn, hBA hx.1⟩
  · exact Or.inr ⟨⟨hx.1, hn⟩, hx.2⟩

end LeanGeometry.Ilmanen1995
