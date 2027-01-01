module

public import LeanGeometry.Bridges.Kahler.PoincareLelongRamification
import LeanGeometry.Geometry.Complex.LinearStabilizerMeasure

/-! # The ramification pairing on the generic part of each hyperplane

On the cover we may discard intersections and points with extra stabilizers
in each tangential integral. The modified test need not be continuous.
-/

namespace LeanGeometry.Kahler

open MeasureTheory Filter

variable {m : ℕ} {H : Type*} [Group H] [Finite H]
    (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
local notation "V" => (Fin (m + 1) → ℂ)
local notation "T" => (Fin m → ℂ)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V ρ)
local notation "𝒜" => (Representation.reflectingHyperplanes σ)

/-- The exceptional set is null in any tangential coordinates. -/
public theorem ae_eq_hyperplane_slice_of_eq_on_generic {Y : Type*} {φ ψ : V → Y}
    (D : 𝒜) (a : D.val ≃L[ℂ] T)
    (he : ∀ z : V, z ∈ D.val → (σ).stabilizer z = linearFixingSubgroup ρ D.val →
      (∀ F : 𝒜, F ≠ D → z ∉ F.val) → φ z = ψ z) :
    (fun y : T ↦ φ (a.symm y : V)) =ᵐ[volume] fun y : T ↦ ψ (a.symm y : V) := by
  let μ : Measure D.val := (volume : Measure T).map a.symm
  let : μ.IsAddHaarMeasure := a.symm.isAddHaarMeasure_map volume
  have havoid : ∀ᵐ z ∂μ, ∀ F : 𝒜, F ≠ D → z.val ∉ F.val := by
    refine ae_all_iff.mpr fun F ↦ ?_
    by_cases hn : F = D
    · exact Eventually.of_forall fun _ h ↦ (h hn).elim
    have hz : ∀ᵐ z ∂μ, z.val ∉ F.val := by
      rw [ae_iff]
      simp only [not_not]
      exact addHaar_inter_reflectingHyperplanes_eq_zero ρ D.val μ D.property F.property
        (fun h ↦ hn (Subtype.ext h))
    exact hz.mono fun _ h _ ↦ h
  have h : ∀ᵐ z ∂μ, φ z.val = ψ z.val := by
    filter_upwards [ae_stabilizer_eq_linearFixingSubgroup ρ D.val μ, havoid] with z hs hz
    exact he z.val z.property hs hz
  exact ae_of_ae_map (p := fun z : D.val ↦ φ z.val = ψ z.val)
    a.symm.continuous.measurable.aemeasurable h

/-- Transfer integrability on an individual slice, without ambient regularity. -/
public theorem integrable_hyperplane_slice_of_eq_on_generic {Y : Type*} [NormedAddCommGroup Y]
    {φ ψ : V → Y} (D : 𝒜) (a : D.val ≃L[ℂ] T)
    (he : ∀ z : V, z ∈ D.val → (σ).stabilizer z = linearFixingSubgroup ρ D.val →
      (∀ F : 𝒜, F ≠ D → z ∉ F.val) → φ z = ψ z)
    (hi : Integrable (fun y : T ↦ φ (a.symm y : V))) :
    Integrable (fun y : T ↦ ψ (a.symm y : V)) :=
  hi.congr (ae_eq_hyperplane_slice_of_eq_on_generic ρ D a he)

/-- The full ramification pairing only uses the generic part of each hyperplane. -/
public theorem ramificationIntegral_congr_of_eq_on_generic
    {φ ψ : V → ℝ} (B : ∀ D : 𝒜, ReflectionCoordinates ρ D.val)
    (he : ∀ D : 𝒜, ∀ z : V, z ∈ D.val →
      (σ).stabilizer z = linearFixingSubgroup ρ D.val →
      (∀ F : 𝒜, F ≠ D → z ∉ F.val) → φ z = ψ z)
    (u v : V) :
    ramificationIntegral ρ B φ u v = ramificationIntegral ρ B ψ u v := by
  unfold ramificationIntegral
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  unfold ReflectionCoordinates.hyperplaneIntegral
  rw [integral_congr_ae
    (ae_eq_hyperplane_slice_of_eq_on_generic ρ D (B D).tangentEquiv (he D))]

/-- A complex test may be changed arbitrarily at intersections and points
with extra stabilizers, in any tangential coordinates. -/
public theorem integral_hyperplane_slice_congr_of_eq_on_generic {φ ψ : V → ℂ}
    (D : 𝒜) (a : D.val ≃L[ℂ] T)
    (he : ∀ z : V, z ∈ D.val → (σ).stabilizer z = linearFixingSubgroup ρ D.val →
      (∀ F : 𝒜, F ≠ D → z ∉ F.val) → φ z = ψ z)
    (hi : Integrable (fun y : T ↦ φ (a.symm y : V))) :
    Integrable (fun y : T ↦ ψ (a.symm y : V)) ∧
    (∫ y : T, φ (a.symm y : V)) = ∫ y : T, ψ (a.symm y : V) := by
  have h := ae_eq_hyperplane_slice_of_eq_on_generic ρ D a he
  exact ⟨hi.congr h, integral_congr_ae h⟩

/-- The modified tests have the same tangential integrals, individually
and with the ramification multiplicities. Each hyperplane has its own test. -/
public theorem integral_ramification_slices_congr_of_eq_on_generic
    (a : ∀ D : 𝒜, D.val ≃L[ℂ] T) {f g : 𝒜 → V → ℂ}
    (he : ∀ D : 𝒜, ∀ z : V, z ∈ D.val →
      (σ).stabilizer z = linearFixingSubgroup ρ D.val →
      (∀ F : 𝒜, F ≠ D → z ∉ F.val) → f D z = g D z)
    (hi : ∀ D : 𝒜, Integrable (fun y : T ↦ f D ((a D).symm y : V))) :
    (∀ D : 𝒜, Integrable (fun y : T ↦ g D ((a D).symm y : V)) ∧
      (∫ y : T, f D ((a D).symm y : V)) = ∫ y : T, g D ((a D).symm y : V)) ∧
    (∑ D : 𝒜, ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) •
      ∫ y : T, f D ((a D).symm y : V)) =
    ∑ D : 𝒜, ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) •
      ∫ y : T, g D ((a D).symm y : V) := by
  have h (D : 𝒜) := integral_hyperplane_slice_congr_of_eq_on_generic ρ D (a D) (he D) (hi D)
  refine ⟨h, Finset.sum_congr rfl fun D _ ↦ ?_⟩
  rw [(h D).2]

end LeanGeometry.Kahler
