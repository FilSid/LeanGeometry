module

import LeanGeometry
import LeanGeometryTests.QValuedDirichlet
import LeanGeometryTests.QValuedInterval
import Mathlib.Util.AssertNoSorry

/-! Tests of the public Q-valued API using only the root library's import. -/
namespace LeanGeometryTests.QValued

open LeanGeometry.QValued MeasureTheory
attribute [local instance] matchingMetric

-- Almgren's metric is usable without globally installing an instance on Sym.
example {E : Type*} [NormedAddCommGroup E] {Q : ℕ} (s : Sym E Q) :
    dist s s = 0 :=
  matchingDist_self s

-- Both the bi-Lipschitz estimates and the global retraction survive the port.
example (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ (N : ℕ) (C : ℝ) (K : NNReal)
      (ξ : Sym (EuclideanSpace ℝ (Fin n)) Q → EuclideanSpace ℝ (Fin N))
      (ρ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      0 < C ∧ Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      (∀ s t, dist s t ≤ C * dist (ξ s) (ξ t)) ∧
      LipschitzWith K ρ ∧ (∀ x, ρ x ∈ Set.range ξ) ∧ ∀ x ∈ Set.range ξ, ρ x = x :=
  almgren_embedding_and_retraction Q n

example (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ (N : ℕ) (C : ℝ),
      0 < C ∧ ∃ ξ : Sym (EuclideanSpace ℝ (Fin n)) Q → EuclideanSpace ℝ (Fin N),
      Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      (∀ s t, dist s t ≤ C * dist (ξ s) (ξ t)) ∧
      ∀ s, ∃ δ > (0 : ℝ), ∀ t, dist s t < δ → dist (ξ s) (ξ t) = dist s t :=
  white_bilipschitz_embedding Q n

-- For an open domain the conclusion is strong affine approximation, not just
-- scalar approximate differentiability.
example {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : ℕ} [NeZero Q] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → Sym E Q} {Ω : Set X} {K : NNReal}
    (hΩ : IsOpen Ω) (hf : LipschitzOnWith K f Ω) :
    ∀ᵐ x ∂μ, x ∈ Ω → ∃ (a : Fin Q → E) (L : Fin Q → X →L[ℝ] E),
      HasQFDerivAt f a L x :=
  ae_hasQFDerivAt_of_lipschitzOnWith hΩ hf

assert_no_sorry LeanGeometry.QValued.measurable_selection
assert_no_sorry LeanGeometry.QValued.dls_interval_sobolev_selection
assert_no_sorry LeanGeometry.QValued.dls_interval_least_derivative
assert_no_sorry LeanGeometry.QValued.lipschitz_decomposition
assert_no_sorry LeanGeometry.QValued.lipschitz_decomposition_of_oscillation
assert_no_sorry LeanGeometry.QValued.ae_hasQFDerivAt_of_lipschitzOnWith
assert_no_sorry LeanGeometry.QValued.almgren_embedding_and_retraction
assert_no_sorry LeanGeometry.QValued.white_bilipschitz_embedding
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_8
assert_no_sorry LeanGeometry.QValued.dls_chainRule_ii_counterexample

end LeanGeometryTests.QValued
