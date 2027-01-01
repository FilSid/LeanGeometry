module

public import LeanGeometry.Bridges.Kahler.FiniteLinearIntegral

/-! # Integrals over a selector of constant multiplicity -/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set

variable {m : ℕ} {H : Type*} [Group H] [Finite H]
local notation "V" => (Fin m → ℂ)

variable (τ : ContRepresentation ℂ H (Fin m → ℂ))
    {S : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ} {r : ℕ}

/-- Count the group elements taking a point into the selector. This counts
every element of the kernel, even when the representation is nonfaithful. -/
theorem card_smul_integral_eq_card_smul_setIntegral (hS : MeasurableSet S) (hf : Integrable f)
    (h : ∀ g p, f p = |((τ g).restrictScalars ℝ).det| • f (τ g p))
    (hc : ∀ᵐ p, f p ≠ 0 → Nat.card {g : H // τ g p ∈ S} = r) :
    (r : ℝ) • (∫ p, f p) = (Nat.card H : ℝ) • ∫ p in S, f p := by
  classical
  let := Fintype.ofFinite H
  have hm (g : H) : MeasurableSet (τ g ⁻¹' S) := hS.preimage (τ g).continuous.measurable
  have he (g : H) : (∫ p, (τ g ⁻¹' S).indicator f p) = ∫ p in S, f p := by
    have hs : Function.Surjective (τ g) :=
      fun p ↦ ⟨τ g⁻¹ p, ContRepresentation.apply_inv_apply ℂ V τ g p⟩
    rw [integral_indicator (hm g), ← setIntegral_image_contRepresentation_eq τ g (hm g)
      (fun p _ ↦ h g p), image_preimage_eq S hs]
  have ha : (fun p ↦ (r : ℝ) • f p) =ᵐ[volume] fun p ↦ ∑ g : H, (τ g ⁻¹' S).indicator f p := by
    filter_upwards [hc] with p hp
    by_cases hz : f p = 0
    · simp [indicator, hz]
    have hcard := hp hz
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    simp only [indicator, mem_preimage, ← Finset.sum_filter, Finset.sum_const, hcard,
      Nat.cast_smul_eq_nsmul]
  rw [← integral_smul, integral_congr_ae ha, integral_finsetSum]
  · simp_rw [he]
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  · exact fun g _ ↦ hf.indicator (hm g)

/-- The ramification weight on the cover gives the factor `1 - 1/r`
on a selector of positive multiplicity `r`. -/
theorem inv_card_smul_integral_eq_one_sub_inv_smul_setIntegral
    (hS : MeasurableSet S) (hf : Integrable f)
    (h : ∀ g p, f p = |((τ g).restrictScalars ℝ).det| • f (τ g p)) (hr : 0 < r)
    (hc : ∀ᵐ p, f p ≠ 0 → Nat.card {g : H // τ g p ∈ S} = r) :
    (Nat.card H : ℝ)⁻¹ • (((r : ℝ) - 1) • (∫ p, f p)) =
      (1 - 1 / (r : ℝ)) • ∫ p in S, f p := by
  have hH : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have he := card_smul_integral_eq_card_smul_setIntegral τ hS hf h hc
  rw [inv_smul_eq_iff₀ hH, smul_comm (Nat.card H : ℝ), ← he, smul_smul, sub_mul,
    one_mul, div_mul_cancel₀ _ hr']

end LeanGeometry.Kahler
