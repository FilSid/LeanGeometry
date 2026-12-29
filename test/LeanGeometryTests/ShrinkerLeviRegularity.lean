module

import LeanGeometry.Bridges.Kahler.LeviRegularity
import Mathlib.Util.AssertNoSorry

/-! The weak matrix enters only through its trace and directional tests. -/

open LeanGeometry.Kahler
open KAWA MeasureTheory TopologicalSpace Matrix
open scoped Distributions ContDiff ComplexOrder

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "q" => euclideanModelEquiv n
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

example (hf : ContinuousOn f U)
    (A H : E → M) (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) U)
    (hp : ∀ x ∈ U, (A x).PosDef) {b : ℝ}
    (ht : ∀ᵐ x ∂volume.restrict U, (H x).IsHermitian ∧ (A x * H x).trace.re = b)
    (hw : ∀ u : V, let L := fun x ↦ 2 * (star u ⬝ᵥ (H x *ᵥ u)).re
      LocallyIntegrableOn L U volume ∧ ∀ φ : 𝓓(U, ℝ),
        (∫ x, weakLevi φ (q u) x * f x) = ∫ x, φ x * L x) :
    ContDiffOn ℝ ∞ f U :=
  contDiffOn_of_weakLevi_trace hf A H ha hp ht hw

assert_no_sorry LeanGeometry.Kahler.contDiffOn_of_weakLevi_trace
