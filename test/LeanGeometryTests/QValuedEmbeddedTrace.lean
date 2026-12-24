module

import LeanGeometry.GMT.QValued.DLSEmbeddedTrace
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedEmbeddedTrace
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

open TauCeti
variable {m n Q N : ℕ} {Ω : Opens (Source (m+1))}
  {f a : Source (m+1) → Sym (Source n) Q}
  (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set (Source (m+1))))
  (hf : MemMetricSobolev Ω 2 f)

include h hb hf
example :
    HasSobolevTrace Ω f a ↔ ∀ {K : ℝ≥0} (φ : Sym (Source n) Q → ℝ), LipschitzWith K φ →
      ∃ w : W1p volume Ω 2,
        (W1p.valueL w : Source (m+1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Source (m+1)))] φ ∘ f ∧
        (dlsScalarTrace h hb w : Source (m+1) → ℝ) =ᵐ[dlsBoundaryMeasure Ω] φ ∘ a :=
  dls_proposition_4_5_iff_two h hb hf

example {ξ : Sym (Source n) Q → Source N} (hl : LipschitzWith 1 ξ) (hi : Function.Injective ξ) :
    HasSobolevTrace Ω f a ↔ ∀ i : Fin N, ∃ w : W1p volume Ω 2,
      (W1p.valueL w : Source (m+1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Source (m+1)))]
        (fun x => ξ (f x) i) ∧
      (dlsScalarTrace h hb w : Source (m+1) → ℝ) =ᵐ[dlsBoundaryMeasure Ω]
        fun x => ξ (a x) i :=
  dls_proposition_2_10_embedding_two h hb hf hl hi

assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.congr_boundary
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.classical_test
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_5_iff_two
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_10_embedding_two

end LeanGeometryTests.QValuedEmbeddedTrace
