module

public import LeanGeometry.Bridges.Kahler.PoincareLelongTestForm
public import LeanGeometry.Bridges.Kahler.RamificationProduct

/-! # The ramification product paired with complementary test forms -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Complex

variable {m : ℕ} {H : Type*} [Group H] [Finite H]
    (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
    (B : ∀ D : ↥((ContRepresentation.toRepresentation ℂ H
      (Fin (m + 1) → ℂ) ρ).reflectingHyperplanes), ReflectionCoordinates ρ D.val)
local notation "V" => (Fin (m + 1) → ℂ)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V ρ)
local notation "𝒜" => (Representation.reflectingHyperplanes σ)

/-- The single-hyperplane formulas give the weighted sum for the whole
product. The logarithms need agree with the sum only almost everywhere. -/
theorem integral_log_normSq_ramificationProduct_smul {T : V → ℂ} {S : 𝒜 → ℂ}
    (h : ∀ D : 𝒜, Integrable (fun z ↦ Real.log (normSq ((B D).e z).1) • T z) ∧
      (∫ z, Real.log (normSq ((B D).e z).1) • T z) = (2 * Real.pi) • S D) :
    Integrable (fun z ↦ Real.log (normSq (ramificationProduct ρ B z)) • T z) ∧
    (∫ z, Real.log (normSq (ramificationProduct ρ B z)) • T z) =
      (2 * Real.pi) • ∑ D : 𝒜, ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) • S D := by
  let c (D : 𝒜) := (Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1
  let F (D : 𝒜) (z : V) := Real.log (normSq ((B D).e z).1) • T z
  have he : (fun z ↦ Real.log (normSq (ramificationProduct ρ B z)) • T z) =ᵐ[volume]
      fun z ↦ ∑ D : 𝒜, c D • F D z := by
    filter_upwards [log_normSq_ramificationProduct_ae ρ B] with z hz
    rw [hz, ramificationPotential, Finset.sum_smul]
    exact Finset.sum_congr rfl fun D _ ↦ mul_smul _ _ _
  have hi : ∀ D ∈ Finset.univ, Integrable (fun z ↦ c D • F D z) :=
    fun D _ ↦ (h D).1.smul (c D)
  refine ⟨(integrable_finsetSum _ hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum _ hi, Finset.smul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  unfold F
  rw [integral_smul, (h D).2, smul_comm]

open TopologicalSpace
open scoped Distributions

/-- Poincaré–Lelong for the full product on the cover, with the complex
orientation on the ambient space and each reflecting hyperplane. -/
theorem integral_log_normSq_ramificationProduct_smul_testDDC
    {Ω : Opens V} (η : 𝓓(Ω, V [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
    let R := fun (D : 𝒜) (p : Fin m → ℂ) ↦
      η ((B D).tangentEquiv.symm p : V)
        (fun i ↦ ((B D).tangentEquiv.symm (complexFrame m i) : V))
    let L := fun z ↦ Real.log (normSq (ramificationProduct ρ B z)) • testDDC Ω (m + m) η z v
    Integrable L ∧ (∀ D, Integrable (R D)) ∧
      (∫ z, L z) = (2 * Real.pi) • ∑ D : 𝒜,
        ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) • ∫ p, R D p := by
  intro v R L
  have h (D : 𝒜) :=
    (B D).integral_log_normSq_fst_smul_testDDC (B D).tangentEquiv η
  obtain ⟨hi, he⟩ := integral_log_normSq_ramificationProduct_smul ρ B
    (T := fun z ↦ testDDC Ω (m + m) η z v) (S := fun D ↦ ∫ p, R D p)
    (fun D ↦ ⟨(h D).1, (h D).2.2⟩)
  exact ⟨hi, fun D ↦ (h D).2.1, he⟩

end LeanGeometry.Kahler
