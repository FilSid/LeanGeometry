module

public import LeanGeometry.Ilmanen1995.MaterialProjectionAreaBudget

/-! # The area cost of the actual material fiber on a native planar branch -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set

open scoped ENNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [SecondCountableTopology M] in
/-- The constant natural sheet count of an actual projection covering,
multiplied by orthonormally normalized planar area of its base, is bounded
by the area of the material open patch over that same base. -/
public theorem ProperImmersedSurfaceSlice.native_cover_fiber_card_mul_area_le_area
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {U : Set M} (hU : MeasurableSet U) {D : Set P} (hD : IsOpen D)
    (hConn : IsPreconnected D) {w : P} (hw : w ∈ D)
    (hCover : IsCoveringMapOn
      (U.domRestrict (P.orthogonalProjectionOnto ∘ S.position)) D)
    (hFinite : (U ∩ (P.orthogonalProjectionOnto ∘ S.position) ⁻¹' {w}).Finite) :
    let g := P.orthogonalProjectionOnto ∘ S.position
    (Nat.card ↥(U ∩ g ⁻¹' {w}) : ℝ≥0∞) * volume (e '' D) ≤ S.area (U ∩ g ⁻¹' D) := by
  intro g
  let p (z : M) := e (g z)
  have hD' : IsOpen (e '' D) := e.toHomeomorph.isOpenMap D hD
  have hConn' : IsPreconnected (e '' D) := hConn.image e e.continuous.continuousOn
  have heD : e.toHomeomorph.symm ⁻¹' D = e '' D := by
    ext v
    change e.symm v ∈ D ↔ v ∈ e '' D
    constructor
    · intro hv
      exact ⟨e.symm v,hv,e.apply_symm_apply _⟩
    · rintro ⟨v,hv,rfl⟩
      simpa only [e.symm_apply_apply] using hv
  have hCover' : IsCoveringMapOn (U.domRestrict p) (e '' D) := by
    rw [← heD]
    exact hCover.homeomorph_comp e.toHomeomorph
  have hArea := S.covering_fiber_card_mul_volume_le_area P e hU hD'.measurableSet
    hConn' hCover' (mem_image_of_mem e hw)
  change (ENat.card ↥((U.domRestrict p) ⁻¹' {e w}) : ℝ≥0∞) * volume (e '' D) ≤
    S.area (U ∩ p ⁻¹' (e '' D)) at hArea
  have hBase : p ⁻¹' (e '' D) = g ⁻¹' D := by
    ext z
    change e (g z) ∈ e '' D ↔ g z ∈ D
    constructor
    · rintro ⟨v,hv,heq⟩
      exact e.injective heq ▸ hv
    · exact mem_image_of_mem _
  let v : ↥((U.domRestrict p) ⁻¹' {e w}) ≃ ↥(U ∩ g ⁻¹' {w}) :=
    { toFun := fun z ↦ ⟨z.val.val,z.val.property,e.injective z.property⟩
      invFun := fun z ↦ ⟨⟨z.val,z.property.1⟩,congrArg e z.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Finite ↥(U ∩ g ⁻¹' {w}) := hFinite
  rw [hBase, ENat.card_congr v, ENat.card_eq_coe_natCard, ENat.toENNReal_coe] at hArea
  exact hArea

end LeanGeometry.Ilmanen1995
