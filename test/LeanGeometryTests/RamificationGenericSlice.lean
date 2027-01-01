module

import LeanGeometry.Bridges.Kahler.RamificationGenericSlice
import LeanGeometry.Bridges.Kahler.RamificationProduct
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open MeasureTheory Filter

variable {m : ℕ} {H : Type*} [Group H] [Finite H]
    (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
local notation "V" => (Fin (m + 1) → ℂ)
local notation "T" => (Fin m → ℂ)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V ρ)
local notation "𝒜" => (Representation.reflectingHyperplanes σ)

variable {φ ψ : (Fin (m + 1) → ℂ) → ℝ}
variable (B : ∀ D : ↥((ContRepresentation.toRepresentation ℂ H
    (Fin (m + 1) → ℂ) ρ).reflectingHyperplanes), ReflectionCoordinates ρ D.val)

example (he : ∀ D : 𝒜, ∀ z : V, z ∈ D.val →
    (σ).stabilizer z = linearFixingSubgroup ρ D.val →
    (∀ F : 𝒜, F ≠ D → z ∉ F.val) → φ z = ψ z) (u v : V) :
    ramificationIntegral ρ B φ u v = ramificationIntegral ρ B ψ u v :=
  ramificationIntegral_congr_of_eq_on_generic ρ B he u v

open KAWA

-- Delete intersections and points with larger stabilizer from the divisor.
-- The original smooth test is retained on the weak Hessian side.
example (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    let S := {z : V | ∃ D : 𝒜, z ∈ D.val ∧
      (σ).stabilizer z = linearFixingSubgroup ρ D.val ∧
      ∀ F : 𝒜, F ≠ D → z ∉ F.val}
    (∀ D : 𝒜, Integrable (fun y : T ↦ S.indicator φ ((B D).tangentEquiv.symm y : V))) ∧
    ramificationIntegral ρ B φ u v = ramificationIntegral ρ B (S.indicator φ) u v ∧
    (∫ z, Real.log (Complex.normSq (ramificationProduct ρ B z)) * localDDC φ z ![u,v]) =
      2 * Real.pi * ramificationIntegral ρ B (S.indicator φ) u v := by
  intro S
  have he : ∀ D : 𝒜, ∀ z : V, z ∈ D.val →
      (σ).stabilizer z = linearFixingSubgroup ρ D.val →
      (∀ F : 𝒜, F ≠ D → z ∉ F.val) → φ z = S.indicator φ z :=
    fun D _ hz hs ha ↦ (Set.indicator_of_mem (show _ ∈ S from ⟨D, hz, hs, ha⟩) φ).symm
  have hr := ramificationIntegral_congr_of_eq_on_generic ρ B he u v
  refine ⟨fun D ↦ ?_, hr, ?_⟩
  · exact integrable_hyperplane_slice_of_eq_on_generic ρ D (B D).tangentEquiv (he D)
      ((B D).integrable_hyperplane_slice (B D).tangentEquiv hφ.continuous hc)
  · rw [integral_log_normSq_ramificationProduct_mul_localDDC ρ B hφ hc, hr]

assert_no_sorry ae_eq_hyperplane_slice_of_eq_on_generic
assert_no_sorry integrable_hyperplane_slice_of_eq_on_generic
assert_no_sorry ramificationIntegral_congr_of_eq_on_generic

end LeanGeometry.Kahler

namespace LeanGeometry.Kahler

open MeasureTheory Filter

variable {m : ℕ} {H : Type*} [Group H] [Finite H]
    (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
local notation "V" => (Fin (m + 1) → ℂ)
local notation "T" => (Fin m → ℂ)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V ρ)
local notation "𝒜" => (Representation.reflectingHyperplanes σ)

example {Y : Type*} {φ ψ : V → Y} (D : 𝒜) (a : D.val ≃L[ℂ] T)
    (he : ∀ z : V, z ∈ D.val → (σ).stabilizer z = linearFixingSubgroup ρ D.val →
      (∀ F : 𝒜, F ≠ D → z ∉ F.val) → φ z = ψ z) :
    (fun y : T ↦ φ (a.symm y : V)) =ᵐ[volume] fun y : T ↦ ψ (a.symm y : V) :=
  ae_eq_hyperplane_slice_of_eq_on_generic ρ D a he

open TopologicalSpace
open scoped Distributions

-- Restrict a compactly supported complex-valued form to each tangent tuple.
-- The modified form need only agree on the generic part of the divisor.
example (B : ∀ D : 𝒜, ReflectionCoordinates ρ D.val) {Ω : Opens V}
    (η : 𝓓(Ω, V [⋀^Fin (2 * m)]→L[ℝ] ℂ)) (ξ : V → V [⋀^Fin (2 * m)]→L[ℝ] ℂ)
    (w : Fin (2 * m) → T)
    (he : ∀ D : 𝒜, ∀ z : V, z ∈ D.val →
      (σ).stabilizer z = linearFixingSubgroup ρ D.val →
      (∀ F : 𝒜, F ≠ D → z ∉ F.val) → η z = ξ z) :
    let R := fun (θ : V → V [⋀^Fin (2 * m)]→L[ℝ] ℂ) (D : 𝒜) (y : T) ↦
      θ ((B D).tangentEquiv.symm y : V) (fun i ↦ ((B D).tangentEquiv.symm (w i) : V))
    (∀ D : 𝒜, Integrable (R ξ D) ∧ (∫ y, R η D y) = ∫ y, R ξ D y) ∧
    (∑ D : 𝒜, ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) • ∫ y, R η D y) =
      ∑ D : 𝒜, ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) • ∫ y, R ξ D y := by
  intro R
  let a (D : 𝒜) := (B D).tangentEquiv
  let t (D : 𝒜) (i : Fin (2 * m)) : V := (a D).symm (w i)
  refine integral_ramification_slices_congr_of_eq_on_generic ρ a
    (f := fun D z ↦ η z (t D)) (g := fun D z ↦ ξ z (t D)) ?_ ?_
  · intro D z hz hs ha
    rw [he D z hz hs ha]
  intro D
  let L := ContinuousAlternatingMap.apply ℝ V ℂ (t D)
  have hc : Continuous (fun z ↦ η z (t D)) := L.continuous.comp η.continuous
  have hk : HasCompactSupport (fun z ↦ η z (t D)) :=
    η.hasCompactSupport.comp_left (map_zero L)
  have hm := hc.comp (continuous_subtype_val.comp (a D).symm.continuous)
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp
    ((B D).integrable_hyperplane_slice (a D) hc.norm hk.norm)

assert_no_sorry integral_hyperplane_slice_congr_of_eq_on_generic
assert_no_sorry integral_ramification_slices_congr_of_eq_on_generic

end LeanGeometry.Kahler
