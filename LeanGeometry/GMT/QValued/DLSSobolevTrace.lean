module

public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
public import LeanGeometry.GMT.QValued.DLSBoundaryDirichlet
import LeanGeometry.GMT.QValued.DLSZeroBoundary
import LeanGeometry.GMT.QValued.DLSChartMean
import LeanGeometry.GMT.QValued.DLSTraceGluing
import LeanGeometry.GMT.QValued.DLSTraceLocalMean
import LeanGeometry.GMT.QValued.DLSTraceLocalization
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Scalar trace existence and the zero-trace kernel on Lipschitz domains

The two scalar inputs to DLS Theorem 0.8 at exponent two are consequences
of the local graph condition in Definition 0.7. Existence is local on the
boundary. The kernel proof transfers multiplications by arbitrary test
cutoffs to chart domains and back, then glues the zero-trace approximations.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Set TauCeti Bornology
open scoped Topology ContDiff

variable {n : ℕ} {Ω : Opens (Source (n+1))}
local notation "X" => Source (n+1)

/-- A chart provides local trace values by localizing with a multiplier
equal to one on a smaller neighborhood. -/
theorem HasDLSBoundaryCharts.scalarTraceExists (h : HasDLSBoundaryCharts Ω)
    (hb : IsBounded (Ω : Set X)) : ScalarTraceExists Ω := by
  intro w
  apply dls_glue_mean_traces hb w
  intro y hy
  obtain ⟨c,s,hs,hys,he⟩ := h y hy
  obtain ⟨ψ,hψ,_,hone,hc,ht⟩ := isCompact_singleton.exists_contDiff_cutoff hs
    (singleton_subset_iff.mpr hys)
  obtain ⟨v,hv,_⟩ := dls_trace_localize hs he w hψ hc ht
  let t := s ∩ interior (ψ ⁻¹' {1})
  have ho : IsOpen t := hs.inter isOpen_interior
  have htv : (W1p.valueL v : X → ℝ) =ᵐ[volume.restrict (t ∩ (c.domain : Set X))]
      (W1p.valueL w : X → ℝ) := by
    filter_upwards [ae_restrict_mem (ho.inter c.domain.isOpen).measurableSet,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hv] with x hx hval
    have h1 : ψ x = 1 := (show x ∈ ψ ⁻¹' ({1} : Set ℝ) from interior_subset hx.1.2)
    rw [hval,h1,one_mul]
  exact ⟨t,c.traceValue v,ho,⟨hys,hone (mem_singleton y)⟩,
    dls_local_mean_of_cutoff ho (fun x hx => he x hx.1) htv
      (c.traceValue_memLp v) (c.traceValue_mean v)⟩

/-- Vanishing of the physical mean trace implies approximation in the
Sobolev norm by compactly supported smooth functions. -/
theorem HasDLSBoundaryCharts.zero_mem (h : HasDLSBoundaryCharts Ω)
    (hb : IsBounded (Ω : Set X)) (w : W1p volume Ω 2)
    (hw : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0) :
    w ∈ w1p0Submodule volume Ω 2 := by
  apply dls_trace_globalize hb w
  intro y hy
  obtain ⟨c,s,hs,hys,he⟩ := h y hy
  refine ⟨s,hs,hys,?_⟩
  intro ψ hψ hc ht
  obtain ⟨v,hv,hback⟩ := dls_trace_localize hs he w hψ hc ht
  exact hback (c.zero_mem v (dls_zero_mean_of_cutoff hs he hw hψ hc ht hv))

/-- On a bounded Lipschitz open set every real W¹,² function has an L²
trace, attained in mean at surface-almost every boundary point. -/
theorem IsDLSLipschitzDomain.scalarTraceExists (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) : ScalarTraceExists Ω :=
  h.charts.scalarTraceExists hb

/-- The kernel of the scalar mean trace on a bounded Lipschitz open set
is exactly W¹,²₀. -/
theorem IsDLSLipschitzDomain.scalarTraceKernel (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) : ScalarTraceKernel Ω :=
  scalarTraceKernel_of_zero_mem hb (h.scalarTraceExists hb) (h.charts.zero_mem hb)

end LeanGeometry.QValued
