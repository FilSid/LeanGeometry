module

import LeanGeometry.Geometry.Kahler.LeviCoefficients
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Complex Metric Set TopologicalSpace
open scoped RealInnerProductSpace ComplexOrder ContDiff Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "Model" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n
local notation "Idx" => (Fin n × Fin n × Fin 4)

example {U : Opens Model} (A : Model → M)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) U)
    (hp : ∀ x ∈ U, (A x).PosDef) {z : Model} (hz : z ∈ U) :
    ∃ (W : Opens Model) (v : Idx → V) (c : Idx → Model → ℝ),
      z ∈ W ∧ W ≤ U ∧ (∀ i, ContDiff ℝ ∞ (c i)) ∧
      ∀ x ∈ W, (∀ B : M, B.IsHermitian →
        (∑ i, c i x * (star (v i) ⬝ᵥ (B *ᵥ v i)).re) = (A x * B).trace.re) ∧
      ∀ ξ : Model, ξ ≠ 0 →
        0 < ∑ i, c i x * (⟪q (v i), ξ⟫ ^ 2 + ⟪I • q (v i), ξ⟫ ^ 2) := by
  exact exists_levi_coefficients A ha hp hz

assert_no_sorry LeanGeometry.Kahler.exists_levi_coefficients
