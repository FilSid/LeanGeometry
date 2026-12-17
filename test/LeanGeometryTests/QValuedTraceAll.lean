module

import LeanGeometry.GMT.QValued.Trace
import LeanGeometry.GMT.QValued.DLSChartTraceAll
import LeanGeometry.GMT.QValued.DLSTraceCylinder
import LeanGeometry.GMT.QValued.DLSTraceDensity
import LeanGeometry.GMT.QValued.DLSTraceGluing
import LeanGeometry.GMT.QValued.DLSTraceLocalMean
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedTraceAll
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

open TauCeti
variable {n N Q : ℕ} {Ω : Opens (Source (n+1))}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {f a : Source (n+1) → Sym E Q}
local notation "X" => Source (n+1)

example (h : IsDLSLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set X))
    (w : W1p volume Ω 1) :
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) (dlsScalarTraceAt h hb 1 w) :=
  dlsScalarTraceAt_mean h hb w

example (h : IsDLSLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω ∞ f) :
    ∃ b, HasSobolevTraceAt Ω ∞ f b ∧
      ∀ c, HasSobolevTraceAt Ω ∞ f c → c =ᵐ[dlsBoundaryMeasure Ω] b :=
  h.trace_exists_at hb hf

example (h : IsDLSLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set X))
    : dlsScalarTraceAt h hb 2 = dlsScalarTrace h hb :=
  dlsScalarTraceAt_two h hb

example (h : IsDLSLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω p f) :
    HasSobolevTraceAt Ω p f a ↔ ∀ {K : ℝ≥0} (φ : Sym E Q → ℝ), LipschitzWith K φ →
      ∃ w : W1p volume Ω p, (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] φ ∘ f ∧
        (dlsScalarTraceAt h hb p w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] φ ∘ a :=
  dls_proposition_4_5_iff h hb hf

example (h : IsDLSLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω p f) {ξ : Sym E Q → Source N} {K : ℝ≥0}
    (hl : LipschitzWith K ξ) (hi : Function.Injective ξ) :
    HasSobolevTraceAt Ω p f a ↔ ∀ i : Fin N, ∃ w : W1p volume Ω p,
      (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] (fun x => ξ (f x) i) ∧
      (dlsScalarTraceAt h hb p w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] fun x => ξ (a x) i :=
  dls_proposition_2_10_embedding h hb hf hl hi

assert_no_sorry LeanGeometry.QValued.DLSTraceChart.mean_of_normal_bounds
assert_no_sorry LeanGeometry.QValued.dls_cylinder_differentiation_all
assert_no_sorry LeanGeometry.QValued.dls_dense_continuous_w1p_all
assert_no_sorry LeanGeometry.QValued.ScalarTraceExistsAt
assert_no_sorry LeanGeometry.QValued.dls_scalar_trace_bound_finite
assert_no_sorry LeanGeometry.QValued.dls_exists_trace_operator
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.pullAll
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.pullAll_value
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.trace_of_slices
assert_no_sorry LeanGeometry.QValued.HasDLSBoundaryCharts.glue_trace
assert_no_sorry LeanGeometry.QValued.HasSobolevTraceAt
assert_no_sorry LeanGeometry.QValued.hasSobolevTraceAt_two
assert_no_sorry LeanGeometry.QValued.HasSobolevTraceAt.unique
assert_no_sorry LeanGeometry.QValued.HasSobolevTraceAt.congr_boundary
assert_no_sorry LeanGeometry.QValued.dls_sobolev_trace_exists_all
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.trace_exists_at
assert_no_sorry LeanGeometry.QValued.hasSobolevTraceAt_iff_density
assert_no_sorry LeanGeometry.QValued.HasSobolevTraceAt.classical_test
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_5_iff
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_10_embedding
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.scalarTraceExistsAt
assert_no_sorry LeanGeometry.QValued.dlsScalarTraceAt
assert_no_sorry LeanGeometry.QValued.dlsScalarTraceAt_mean
assert_no_sorry LeanGeometry.QValued.dls_ballAverage_iff_trace_all
assert_no_sorry LeanGeometry.QValued.dlsScalarTraceAt_of_continuousOn
assert_no_sorry LeanGeometry.QValued.dlsScalarTraceAt_unique
assert_no_sorry LeanGeometry.QValued.dlsScalarTraceAt_two
assert_no_sorry LeanGeometry.QValued.dlsInteriorDensity_le_ae
assert_no_sorry LeanGeometry.QValued.dls_lower_w1p
assert_no_sorry LeanGeometry.QValued.dls_mean_trace_essSup
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.scalar_trace_top
assert_no_sorry LeanGeometry.QValued.dls_scalar_trace_bound_all
assert_no_sorry LeanGeometry.QValued.dls_boundary_reconstruction
assert_no_sorry LeanGeometry.QValued.dls_glue_mean_traces
assert_no_sorry LeanGeometry.QValued.dls_local_mean_of_cutoff
assert_no_sorry LeanGeometry.QValued.dls_scalar_trace_smul

end LeanGeometryTests.QValuedTraceAll
