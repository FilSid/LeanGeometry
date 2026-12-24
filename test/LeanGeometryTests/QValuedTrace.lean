module

import LeanGeometry.GMT.QValued.Trace
import LeanGeometry.GMT.QValued.Dirichlet
import LeanGeometry.GMT.QValued.Compactness
import LeanGeometry.GMT.QValued.DLSChartMean
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSTraceCylinder
import LeanGeometry.GMT.QValued.DLSTraceDensity
import LeanGeometry.GMT.QValued.DLSTraceGluing
import LeanGeometry.GMT.QValued.DLSTraceLocalMean
import LeanGeometry.GMT.QValued.DLSTraceLocalization
import LeanGeometry.GMT.QValued.LipschitzSobolev
import Mathlib.Util.AssertNoSorry

/-! DLS Theorem 0.8 on bounded Lipschitz domains and the scalar trace lemmas used in its proof. -/

noncomputable section
namespace LeanGeometryTests.QValuedTrace
open LeanGeometry.QValued TopologicalSpace MeasureTheory Filter Set TauCeti Bornology
open scoped Topology
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source (m+1))}
  {g : Source (m+1) → Sym (EuclideanSpace ℝ (Fin n)) Q}
local notation "X" => Source (m+1)
local notation "Y" => Sym (EuclideanSpace ℝ (Fin n)) Q

-- The two scalar inputs, with no trace or extension hypothesis.
example (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) (w : W1p volume Ω 2) :
    ∃ a : X → ℝ, MemLp a 2 (dlsBoundaryMeasure Ω) ∧ ∀ᵐ y ∂dlsBoundaryMeasure Ω,
      Tendsto (fun r : ℝ => ⨍ x in Metric.ball y r ∩ (Ω : Set X), |W1p.valueL w x - a y|)
        (𝓝[>] 0) (𝓝 0) :=
  h.scalarTraceExists hb w

example (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) (w : W1p volume Ω 2) :
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0 ↔
      w ∈ w1p0Submodule volume Ω 2 :=
  h.scalarTraceKernel hb w

example (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) :
    ∃ L : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (dlsBoundaryMeasure Ω),
      LinearMap.ker L.toLinearMap = w1p0Submodule volume Ω 2 ∧
      ∀ (w : W1p volume Ω 2) (u : X → ℝ), ContinuousOn u (closure (Ω : Set X)) →
        (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] u →
        (L w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] u :=
  ⟨dlsScalarTrace h hb,dlsScalarTrace_ker h hb,fun _ _ => dlsScalarTrace_of_continuousOn h hb⟩

example (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
  dls_isCompactOperator_valueL hb h.charts

-- Rellich without a common trace, with a bound for the distance to one configuration.
example (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    {u : ℕ → X → Y} {d : ℕ → ℝ} {M R : ℝ}
    (hu : ∀ k, HasDirichletEnergy Ω (u k) (d k)) (hd : ∀ k, d k ≤ M)
    (P : Y) (hl : ∀ k, (eLpNorm (fun x => matchingDist (u k x) P) 2
      (volume.restrict (Ω : Set X))).toReal ≤ R) :
    ∃ (φ : ℕ → ℕ) (F : X → Y) (D : ℝ), StrictMono φ ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (u (φ k) x) (F x)) 2
        (volume.restrict (Ω : Set X))) atTop (𝓝 0) ∧
      HasDirichletEnergy Ω F D ∧ D ≤ liminf d atTop :=
  h.rellich hb hu hd P hl

-- The datum and minimizer have the scalar traces in Definition 0.7.
-- The energy comparison permits any a.e. equal representative b.
example (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hg : MemMetricSobolev Ω 2 g) :
    ∃ (f a : X → Y) (D : ℝ) (hf : MemMetricSobolev Ω 2 f),
      HasSobolevTrace Ω g a ∧ HasSobolevTrace Ω f a ∧ IsDirMinimizing Ω f ∧
      (∀ T, (dlsScalarTrace h hb (dlsProbeW1p hf T) : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω]
        (dlsScalarTrace h hb (dlsProbeW1p hg T) : X → ℝ)) ∧
      HasDirichletEnergy Ω f D ∧ ∀ v b : X → Y, MemMetricSobolev Ω 2 v →
        HasSobolevTrace Ω v b → b =ᵐ[dlsBoundaryMeasure Ω] a →
        ∃ e, HasDirichletEnergy Ω v e ∧ D ≤ e := by
  obtain ⟨f,a,D,hf,ha,ht,hm,hD,hcmp⟩ := dls_theorem_0_8 h hb hg
  refine ⟨f,a,D,hf,ha,ht,hm,?_,hD,?_⟩
  · intro T
    exact (((dls_sobolev_trace_iff_probes h hb hf).mp ht).2.2 T).trans
      (((dls_sobolev_trace_iff_probes h hb hg).mp ha).2.2 T).symm
  · intro v b hv ht' he
    obtain ⟨e,hE,_⟩ := hv.existsUnique_dirichletEnergy Ω.isOpen hb
    exact ⟨e,hE,hcmp v b e hE ht' he⟩

-- An explicit two-valued, nonconstant boundary datum on the unit circle.
private def disk : Opens (Source 2) := ⟨Metric.ball 0 1,Metric.isOpen_ball⟩

example : ∃ (F : Source 2 → Sym ℝ 2) (D : ℝ), HasSobolevTrace disk F forgetLabels ∧
    IsDirMinimizing disk F ∧ HasDirichletEnergy disk F D ∧
    ∀ v : Source 2 → Sym ℝ 2, MemMetricSobolev disk 2 v → HasSobolevTrace disk v forgetLabels →
      ∃ e, HasDirichletEnergy disk v e ∧ D ≤ e := by
  have h : IsDLSLipschitzDomain disk := IsDLSLipschitzDomain.ball 0 1
  have hb : IsBounded (disk : Set (Source 2)) := Metric.isBounded_ball
  have hl := forgetLabels_lipschitz (E := ℝ) (Q := 2)
  have hg : MemMetricSobolev disk 2 (forgetLabels (E := ℝ) (Q := 2)) :=
    (memMetricSobolev_of_lipschitz (m := 2) (Q := 2) (E := ℝ) (u := forgetLabels)
      (disk : Set (Source 2)) disk.isOpen hb (K := 1)
      (fun x y => hl.dist_le_mul x y) 2 (by norm_num)).1
  exact dls_dirichlet_of_trace h hb hg
    ((h.trace_iff_continuousOn hb hl.continuous.continuousOn EventuallyEq.rfl).mpr EventuallyEq.rfl)

end LeanGeometryTests.QValuedTrace

assert_no_sorry LeanGeometry.QValued.DLSTraceChart.traceValue
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.traceValue_memLp
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.traceValue_mean
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.scalarTraceExists
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.zero_mem
assert_no_sorry LeanGeometry.QValued.dls_flat_slices
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.rellich
assert_no_sorry LeanGeometry.QValued.HasDLSBoundaryCharts.scalarTraceExists
assert_no_sorry LeanGeometry.QValued.HasDLSBoundaryCharts.zero_mem
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.scalarTraceExists
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.scalarTraceKernel
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.trace_exists
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.sameTrace_iff
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.trace_closed
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.trace_compactness
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.minimizing_iff
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_8
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_of_trace
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_ball
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.ball
assert_no_sorry LeanGeometry.QValued.DLSTraceChart
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.domain
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.boundary
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.project
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.project_boundary
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.lip_boundary
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.lip_project
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.preimage_domain
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.domain_eq_preimage
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.mem_domain
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.frontier_domain
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.pull
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.pull_value
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.pull_mem_iff
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.ofGraph
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.mem_ofGraph_domain
assert_no_sorry LeanGeometry.QValued.HasDLSBoundaryCharts
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.charts
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.measurableEmbedding_boundary
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.boundaryMeasure_eq
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.boundaryMeasure_le_map
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.map_le_boundaryMeasure
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.ae_boundary_iff
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.memLp_boundary_iff
assert_no_sorry LeanGeometry.QValued.DLSTraceChart.memLp_boundary
assert_no_sorry LeanGeometry.QValued.dlsTraceCylinder
assert_no_sorry LeanGeometry.QValued.dls_cylinder_differentiation
assert_no_sorry LeanGeometry.QValued.dls_w1p_extension
assert_no_sorry LeanGeometry.QValued.dls_dense_continuous_w1p
assert_no_sorry LeanGeometry.QValued.dls_glue_mean_traces
assert_no_sorry LeanGeometry.QValued.dls_local_mean_of_cutoff
assert_no_sorry LeanGeometry.QValued.dls_zero_mean_of_cutoff
assert_no_sorry LeanGeometry.QValued.dls_trace_localize
assert_no_sorry LeanGeometry.QValued.dls_trace_globalize
assert_no_sorry LeanGeometry.QValued.dls_scalar_trace_smul
assert_no_sorry LeanGeometry.QValued.dls_scalar_trace_bound
assert_no_sorry LeanGeometry.QValued.dlsScalarTrace
assert_no_sorry LeanGeometry.QValued.dlsScalarTrace_mean
assert_no_sorry LeanGeometry.QValued.dls_ballAverage_iff_trace
assert_no_sorry LeanGeometry.QValued.dlsScalarTrace_of_continuousOn
assert_no_sorry LeanGeometry.QValued.dlsScalarTrace_unique
assert_no_sorry LeanGeometry.QValued.dlsScalarTrace_ker
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.finite_boundary
assert_no_sorry LeanGeometry.QValued.dls_sobolev_trace_iff_probes
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.trace_iff_continuousOn
assert_no_sorry LeanGeometry.QValued.dls_isCompactOperator_valueL
