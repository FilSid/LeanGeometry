module

public import LeanGeometry.Bridges.Kahler.PoincareLelongRamification
import LeanGeometry.Geometry.Complex.ReflectionInvariant
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The ramification product of a finite complex representation

A single product of normal linear forms represents the ramification divisor
on the entire slice. Its logarithmic squared norm agrees almost everywhere
with the sum of logarithms, so both yield the same weak complex Hessian.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory KAWA Complex
open scoped ContDiff

variable {m : ℕ} {H : Type*}
local notation "V" => (Fin (m + 1) → ℂ)

section

variable [Group H] [Finite H] (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
    (B : ∀ D : ↥((ContRepresentation.toRepresentation ℂ H
      (Fin (m + 1) → ℂ) ρ).reflectingHyperplanes), ReflectionCoordinates ρ D.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V ρ)
local notation "𝒜" => (Representation.reflectingHyperplanes σ)

/-- Product over distinct reflecting hyperplanes with their ramification multiplicities. -/
@[expose] noncomputable def ramificationProduct (z : V) : ℂ :=
  ∏ D : 𝒜, ((B D).e z).1 ^ (Nat.card (linearFixingSubgroup ρ D.val) - 1)

theorem analyticAt_ramificationProduct (z : V) :
    AnalyticAt ℂ (ramificationProduct ρ B) z := by
  unfold ramificationProduct
  refine Finset.analyticAt_fun_prod _ fun D _ ↦ ?_
  exact (((ContinuousLinearMap.fst ℂ ℂ D.val).comp
    (B D).e.toContinuousLinearMap).analyticAt z).pow _

/-- No hyperplane disappears, because its fixing subgroup has order greater than one. -/
theorem ramificationProduct_eq_zero_iff (z : V) :
    ramificationProduct ρ B z = 0 ↔ ∃ D : 𝒜, z ∈ D.val := by
  simp only [ramificationProduct, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  refine exists_congr fun D ↦ ?_
  have hr := one_lt_card_linearFixingSubgroup ρ D.val D.property
  rw [pow_eq_zero_iff (Nat.sub_pos_of_lt hr).ne', (B D).fst_eq_zero_iff]

theorem ae_ramificationProduct_ne_zero : ∀ᵐ z, ramificationProduct ρ B z ≠ 0 := by
  simp only [ne_eq, ramificationProduct_eq_zero_iff, not_exists, ae_all_iff]
  intro D
  have hD : D.val ≠ ⊤ := by
    intro h
    have hq := (σ).finrank_quotient_of_mem_reflectingHyperplanes D.property
    rw [h] at hq
    simp only [Module.finrank_zero_of_subsingleton, zero_ne_one] at hq
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume (D.val.restrictScalars ℝ)
    (mt (Submodule.restrictScalars_eq_top_iff ℝ ℂ V).mp hD)

/-- Pointwise equality off the divisor. At a zero the real logarithm has a
conventional value, so an equality of sums there is not asserted. -/
theorem log_normSq_ramificationProduct {z : V} (hz : ramificationProduct ρ B z ≠ 0) :
    Real.log (normSq (ramificationProduct ρ B z)) = ramificationPotential ρ B z := by
  have hn (D : 𝒜) : ((B D).e z).1 ≠ 0 :=
    fun h ↦ hz ((ramificationProduct_eq_zero_iff ρ B z).mpr ⟨D, (B D).fst_eq_zero_iff z |>.mp h⟩)
  rw [ramificationProduct, map_prod, Real.log_prod, ramificationPotential]
  · refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hr := one_lt_card_linearFixingSubgroup ρ D.val D.property
    rw [map_pow, Real.log_pow, Nat.cast_sub hr.le, Nat.cast_one]
  · exact fun D _ ↦ normSq_eq_zero.not.mpr (pow_ne_zero _ (hn D))

theorem log_normSq_ramificationProduct_ae :
    (fun z ↦ Real.log (normSq (ramificationProduct ρ B z))) =ᵐ[volume]
      ramificationPotential ρ B :=
  (ae_ramificationProduct_ne_zero ρ B).mono fun _ hz ↦ log_normSq_ramificationProduct ρ B hz

theorem locallyIntegrable_log_normSq_ramificationProduct :
    LocallyIntegrable (fun z ↦ Real.log (normSq (ramificationProduct ρ B z))) :=
  (locallyIntegrable_ramificationPotential ρ B).congr (log_normSq_ramificationProduct_ae ρ B).symm

variable {φ : (Fin (m + 1) → ℂ) → ℝ}

theorem integrable_log_normSq_ramificationProduct_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    Integrable (fun z ↦ Real.log (normSq (ramificationProduct ρ B z)) * localDDC φ z ![u,v]) :=
  integrable_mul_localDDC (locallyIntegrable_log_normSq_ramificationProduct ρ B) hφ hc u v

/-- Poincaré–Lelong for the product on the whole chart, including intersections. -/
theorem integral_log_normSq_ramificationProduct_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    (∫ z, Real.log (normSq (ramificationProduct ρ B z)) * localDDC φ z ![u,v]) =
      2 * Real.pi * ramificationIntegral ρ B φ u v := by
  rw [← integral_ramificationPotential_mul_localDDC ρ B hφ hc u v]
  exact integral_congr_ae ((log_normSq_ramificationProduct_ae ρ B).mul
    (Filter.EventuallyEq.rfl (f := fun z ↦ localDDC φ z ![u,v])))

end

/-- For abelian groups the squared modulus is invariant under the whole action. -/
theorem normSq_ramificationProduct_action [CommGroup H] [Finite H]
    (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
    (B : ∀ D : ↥((ContRepresentation.toRepresentation ℂ H
      (Fin (m + 1) → ℂ) ρ).reflectingHyperplanes), ReflectionCoordinates ρ D.val)
    (g : H) (z : V) :
    normSq (ramificationProduct ρ B (ρ g z)) = normSq (ramificationProduct ρ B z) := by
  simp only [ramificationProduct, map_prod, map_pow]
  exact Finset.prod_congr rfl fun D _ ↦ congrArg (· ^ _) ((B D).normSq_fst_action D.property g z)

end LeanGeometry.Kahler
