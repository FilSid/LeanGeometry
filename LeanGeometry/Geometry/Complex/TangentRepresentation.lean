module

public import LeanGeometry.Geometry.Complex.LinearStabilizerMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import LeanGeometry.Geometry.Complex.ReflectionInvariant

/-! # The tangential representation on a reflecting hyperplane -/

public section
namespace LeanGeometry

open MeasureTheory

section Restriction

variable {H E V : Type*} [CommGroup H] [Finite H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : ContRepresentation ℂ H E) {D : Submodule ℂ E}
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)

/-- Restrict the action to a reflecting hyperplane and express it in the
given tangential coordinates, retaining the full group. -/
theorem exists_tangentRepresentation (hD : D ∈ (σ).reflectingHyperplanes)
    (B : D ≃L[ℂ] V) :
    ∃ τ : ContRepresentation ℂ H V,
      ∀ g z, (B.symm (τ g z) : E) = ρ g (B.symm z : E) := by
  let R (g : H) := B.toContinuousLinearMap ∘L
    (ρ g).restrict (p := D) (q := D) (fun _ hx ↦ mapsTo_of_mem_reflectingHyperplanes hD g hx) ∘L
    B.symm.toContinuousLinearMap
  have he (g : H) (z : V) : (B.symm (R g z) : E) = ρ g (B.symm z : E) := by
    simp only [R, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      B.symm_apply_apply, ContinuousLinearMap.coe_restrict_apply]
  refine ⟨.ofMonoidHom { toFun := R, map_one' := ?_, map_mul' := ?_ }, he⟩
  · refine ContinuousLinearMap.ext fun z ↦ B.symm.injective (Subtype.ext ?_)
    rw [he, map_one, one_apply_eq_self, one_apply_eq_self]
  · intro g h
    refine ContinuousLinearMap.ext fun z ↦ B.symm.injective (Subtype.ext ?_)
    rw [mul_apply_eq_comp, he, he, he, map_mul, mul_apply_eq_comp]

end Restriction

section Stabilizers

variable {H E V : Type*} [Group H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : ContRepresentation ℂ H E) {D : Submodule ℂ E} (B : D ≃L[ℂ] V)
    {τ : ContRepresentation ℂ H V}
    (hτ : ∀ g z, (B.symm (τ g z) : E) = ρ g (B.symm z : E))
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)
local notation "T" => (ContRepresentation.toRepresentation ℂ H V τ)

include hτ

/-- Taking tangential coordinates preserves the stabilizer at every point. -/
theorem stabilizer_tangentRepresentation (z : V) :
    (T).stabilizer z = (σ).stabilizer (B.symm z : E) := by
  ext g
  change τ g z = z ↔ ρ g (B.symm z : E) = (B.symm z : E)
  rw [← hτ, Subtype.val_inj, B.symm.injective.eq_iff]

/-- On an open dense set the stabilizer fixes the hyperplane pointwise. -/
theorem isOpen_dense_stabilizer_tangentRepresentation [Finite H] :
    IsOpen {z | (T).stabilizer z = linearFixingSubgroup ρ D} ∧
      Dense {z | (T).stabilizer z = linearFixingSubgroup ρ D} := by
  obtain ⟨ho, hd⟩ := isOpen_dense_stabilizer_eq_linearFixingSubgroup ρ D
  simp only [stabilizer_tangentRepresentation ρ B hτ]
  exact ⟨ho.preimage B.symm.continuous, hd.preimage B.symm.isOpenMap⟩

end Stabilizers

variable {m : ℕ} {H : Type*} [Group H] [Countable H]
    (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)) {D : Submodule ℂ (Fin (m + 1) → ℂ)}
local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)

/-- Almost every tangential parameter has the pointwise stabilizer of the
hyperplane, with respect to Lebesgue measure in the given coordinates. -/
theorem ae_stabilizer_tangentRepresentation (B : D ≃L[ℂ] V) {τ : ContRepresentation ℂ H V}
    (hτ : ∀ g z, (B.symm (τ g z) : E) = ρ g (B.symm z : E)) :
    ∀ᵐ z ∂MeasureTheory.volume, (ContRepresentation.toRepresentation ℂ H V τ).stabilizer z =
      linearFixingSubgroup ρ D := by
  let μ : Measure D := (volume : Measure V).map B.symm
  let : μ.IsAddHaarMeasure := B.symm.isAddHaarMeasure_map volume
  simp only [stabilizer_tangentRepresentation ρ B hτ]
  exact ae_of_ae_map (p := fun x : D ↦
    (ContRepresentation.toRepresentation ℂ H E ρ).stabilizer x.val = linearFixingSubgroup ρ D)
    B.symm.continuous.measurable.aemeasurable (ae_stabilizer_eq_linearFixingSubgroup ρ D μ)

end LeanGeometry
end
