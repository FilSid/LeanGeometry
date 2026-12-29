module

import LeanGeometry.Bridges.Kahler.FiberVarianceElliptic
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Distribution TopologicalSpace LineDeriv
open scoped Distributions ContDiff RealInnerProductSpace

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℂ (Fin n)

example {U : Opens E} (T : 𝓓'(U, ℂ))
    (v : ι → E) (a : ι → E → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (w : κ → E) (b : κ → E → ℝ) (hb : ∀ j, ContDiff ℝ ∞ (b j))
    (d : κ → ℂ)
    (hp : ∀ x ∈ U, ∀ ξ : E, ξ ≠ 0 → 0 < ∑ i, a i x * ⟪v i, ξ⟫ ^ 2)
    (ht : ∀ η : 𝓓(U, ℝ), (∑ i, T (TestFunction.smulLeftCLM (ha i) (∂_{v i} (∂_{v i} η)))) +
      (∑ j, d j * T (TestFunction.smulLeftCLM (hb j) (∂_{w j} η))) = 0) :
    T.singularSupport = ∅ :=
  singularSupport_eq_empty_of_adjoint_tests T v a ha w b hb d hp ht

assert_no_sorry LeanGeometry.Kahler.singularSupport_eq_empty_of_adjoint_tests
