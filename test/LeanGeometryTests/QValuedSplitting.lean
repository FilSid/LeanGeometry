module

import LeanGeometry.GMT.QValued.DLSSobolevSplitting
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedSplitting
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n m Q : ℕ} {Ω : Opens (Source (m+1))}
  {f a : Source (m+1) → Sym (Source n) Q}
local notation "X" => Source (m+1)

example (hQ : 1 < Q) (hΩ : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : IsDirMinimizing Ω f) (ha : HasSobolevTrace Ω f a)
    (T : Sym (Source n) Q) (hmax : ∀ᵐ x ∂dlsBoundaryMeasure Ω,
      matchingDist (a x) T ≤ dlsDecompositionConstant Q * Metric.diam {z | z ∈ T}) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ (g : X → Sym (Source n) K) (h : X → Sym (Source n) L),
        IsDirMinimizing Ω g ∧ IsDirMinimizing Ω h ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set X), (g x).val + (h x).val = (f x).val) ∧
        ∃ D₁ D₂, HasDirichletEnergy Ω g D₁ ∧ HasDirichletEnergy Ω h D₂ ∧
          HasDirichletEnergy Ω f (D₁ + D₂) :=
  dls_proposition_3_6 hQ hΩ hb hf ha T hmax

example {K L : ℕ} {g : X → Sym (Source n) K} {h : X → Sym (Source n) L} {D₁ D₂ : ℝ}
    (hg : HasDirichletEnergy Ω g D₁) (hh : HasDirichletEnergy Ω h D₂)
    (hb : IsBounded (Ω : Set X)) (hc : K + L = Q) :
    ∃ D, HasDirichletEnergy Ω (fun x => dlsJoin hc (g x) (h x)) D ∧ D ≤ D₁ + D₂ :=
  hg.join_le hh hb hc

example {K L : ℕ} {g u : X → Sym (Source n) K} {h v : X → Sym (Source n) L}
    (hu : HasSobolevTrace Ω g u) (hv : HasSobolevTrace Ω h v)
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hg : MemMetricSobolev Ω 2 g) (hh : MemMetricSobolev Ω 2 h) (hc : K + L = Q) :
    HasSobolevTrace Ω (fun x => dlsJoin hc (g x) (h x)) (fun x => dlsJoin hc (u x) (v x)) :=
  hu.join hv hΩ hb hg hh hc

assert_no_sorry LeanGeometry.QValued.dlsPair
assert_no_sorry LeanGeometry.QValued.dlsPair_norm
assert_no_sorry LeanGeometry.QValued.dlsPair_dist
assert_no_sorry LeanGeometry.QValued.dls_product_dist
assert_no_sorry LeanGeometry.QValued.dls_pair_gradient
assert_no_sorry LeanGeometry.QValued.dls_pair_bound_memLp
assert_no_sorry LeanGeometry.QValued.dls_product_distance_bound
assert_no_sorry LeanGeometry.QValued.dlsJoin
assert_no_sorry LeanGeometry.QValued.dlsJoin_val
assert_no_sorry LeanGeometry.QValued.dlsJoin_short
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.memMetric
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.short_comp
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.join
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.join_le
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.of_probe_averages
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.short_comp
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.join
assert_no_sorry LeanGeometry.QValued.dls_short_factors
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.short_pair
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.short_pair
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.short_factors
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_6

end LeanGeometryTests.QValuedSplitting
