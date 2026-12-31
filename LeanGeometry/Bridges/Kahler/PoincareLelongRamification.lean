module

public import LeanGeometry.Bridges.Kahler.PoincareLelongReflection
import LeanGeometry.Geometry.Complex.ReflectionInvariant

/-! # The ramification divisor on a finite linear cover

Sum over the distinct reflecting hyperplanes. The multiplicity upstairs is
the order of the pointwise stabilizer minus one. The logarithmic potential
is locally integrable on the entire cover and its weak complex Hessian is
the sum of the hyperplane pairings, including for tests at intersections.
-/

public section
namespace LeanGeometry

open MeasureTheory KAWA Complex
open scoped ContDiff

variable {m : ℕ} {H : Type*} [Group H]
local notation "V" => (Fin (m + 1) → ℂ)

namespace ReflectionCoordinates

variable {ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)}
    {D : Submodule ℂ (Fin (m + 1) → ℂ)} (B : ReflectionCoordinates ρ D)

/-- The hyperplane pairing is independent of the reflection coordinates,
including the choice of the normal linear form. -/
theorem hyperplaneIntegral_congr (B' : ReflectionCoordinates ρ D)
    {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    B.hyperplaneIntegral φ u v = B'.hyperplaneIntegral φ u v := by
  have h := Kahler.integral_log_normSq_linearCoord_mul_localDDC_congr
    (B.normalCoordEquiv B.tangentEquiv) (B'.normalCoordEquiv B'.tangentEquiv)
    (fun z ↦ by rw [normalCoordEquiv_zero, normalCoordEquiv_zero,
      B.fst_eq_zero_iff, B'.fst_eq_zero_iff]) hφ hc u v
  simp only [normalCoordEquiv_zero, integral_log_normSq_fst_mul_localDDC _ hφ hc] at h
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h

end ReflectionCoordinates

namespace Kahler

variable [Finite H] (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V ρ)
local notation "𝒜" => (Representation.reflectingHyperplanes σ)

/-- Every faithful finite representation admits simultaneous choices of
reflection coordinates, one for each distinct reflecting hyperplane. -/
noncomputable def ramificationCoordinates (hρ : Function.Injective ρ) (D : 𝒜) :
    ReflectionCoordinates ρ D.val :=
  Classical.choice (nonempty_reflectionCoordinates ρ D.val hρ
    ((σ).finrank_quotient_of_mem_reflectingHyperplanes D.property))

variable (B : ∀ D : ↥((ContRepresentation.toRepresentation ℂ H
    (Fin (m + 1) → ℂ) ρ).reflectingHyperplanes), ReflectionCoordinates ρ D.val)

/-- Sum the logarithms of the defining equations with their ramification
multiplicities. The index set counts each hyperplane once. -/
@[expose] noncomputable def ramificationPotential (z : V) : ℝ :=
  ∑ D : 𝒜, ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) *
    Real.log (normSq ((B D).e z).1)

/-- The ramification divisor paired in two constant directions on the cover.
The Poincaré–Lelong factor 2π is kept separate. -/
@[expose] noncomputable def ramificationIntegral (φ : V → ℝ) (u v : V) : ℝ :=
  ∑ D : 𝒜, ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) *
    (B D).hyperplaneIntegral φ u v

/-- Local integrability on the whole representation space. -/
theorem locallyIntegrable_ramificationPotential :
    LocallyIntegrable (ramificationPotential ρ B) := by
  unfold ramificationPotential
  refine locallyIntegrable_finsetSum _ fun D _ ↦ ?_
  exact (B D).locallyIntegrable_log_normSq_fst.smul
    ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1)

variable {φ : (Fin (m + 1) → ℂ) → ℝ}

theorem integrable_ramificationPotential_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    Integrable (fun z ↦ ramificationPotential ρ B z * localDDC φ z ![u,v]) :=
  integrable_mul_localDDC (locallyIntegrable_ramificationPotential ρ B) hφ hc u v

/-- Poincaré–Lelong for the entire ramification divisor. Tests may meet
arbitrary intersections, including the common origin of all hyperplanes. -/
theorem integral_ramificationPotential_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    (∫ z, ramificationPotential ρ B z * localDDC φ z ![u,v]) =
      2 * Real.pi * ramificationIntegral ρ B φ u v := by
  simp only [ramificationPotential, ramificationIntegral, Finset.sum_mul, Finset.mul_sum,
    mul_assoc _ (Real.log _)]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [integral_const_mul, (B D).integral_log_normSq_fst_mul_localDDC hφ hc]
    exact mul_left_comm _ _ _
  · exact fun D _ ↦ ((B D).integrable_log_normSq_fst_mul_localDDC hφ hc u v).const_mul _

/-- Changing the entire family of defining equations preserves the weighted pairing. -/
theorem ramificationIntegral_congr (B' : ∀ D : 𝒜, ReflectionCoordinates ρ D.val)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    ramificationIntegral ρ B φ u v = ramificationIntegral ρ B' φ u v := by
  unfold ramificationIntegral
  exact Finset.sum_congr rfl fun D _ ↦
    congrArg (_ * ·) ((B D).hyperplaneIntegral_congr (B' D) hφ hc u v)

theorem integral_ramificationPotential_mul_localDDC_congr
    (B' : ∀ D : 𝒜, ReflectionCoordinates ρ D.val)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    (∫ z, ramificationPotential ρ B z * localDDC φ z ![u,v]) =
      ∫ z, ramificationPotential ρ B' z * localDDC φ z ![u,v] := by
  rw [integral_ramificationPotential_mul_localDDC ρ B hφ hc,
    integral_ramificationPotential_mul_localDDC ρ B' hφ hc,
    ramificationIntegral_congr ρ B B' hφ hc]

end Kahler
end LeanGeometry
