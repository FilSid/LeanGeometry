module

import LeanGeometry.Bridges.Kahler.PoincareLelongTestForm
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.ReflectionCoordinates

open Kahler KAWA MeasureTheory TopologicalSpace TestFunction
open ContinuousAlternatingMap (pairedWedge pairedWedge_smul_left)
open scoped Distributions ContDiff

variable {m : ℕ} {H : Type*} [Group H]
    {ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)}
    {D : Submodule ℂ (Fin (m + 1) → ℂ)} (B : ReflectionCoordinates ρ D)
local notation "V" => (Fin (m + 1) → ℂ)
local notation "T" => (Fin m → ℂ)
local notation "F" => (V [⋀^Fin (m + m)]→L[ℝ] ℂ)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
local notation "v" => (complexFrame (m + 1) ∘
  Fin.cast (Eq.symm (add_add_add_comm m 1 m 1)))

variable {Ω : Opens (Fin (m + 1) → ℂ)}

example (a : D ≃L[ℂ] T) (η : 𝓓(Ω, F)) :
    let R := fun p : T ↦ η (a.symm p : V) (fun i ↦ (a.symm (complexFrame m i) : V))
    let L := fun z ↦ Real.log (Complex.normSq (B.e z).1) • testDDC Ω (m + m) η z v
    Integrable L ∧ Integrable R ∧ (∫ z, L z) = (2 * Real.pi) • ∫ p, R p :=
  B.integral_log_normSq_fst_smul_testDDC a η

assert_no_sorry integral_log_normSq_fst_smul_testDDC

end LeanGeometry.ReflectionCoordinates
