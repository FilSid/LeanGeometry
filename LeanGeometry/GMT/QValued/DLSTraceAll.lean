module

public import LeanGeometry.GMT.QValued.DLSTraceEndpoint
import LeanGeometry.GMT.QValued.DLSChartTraceAll
import LeanGeometry.GMT.QValued.DLSFlatTraceAll
import LeanGeometry.GMT.QValued.DLSTraceDensity

/-! # The classical scalar Sobolev trace for all exponents

DLS Propositions 2.10 and 4.5. We use the interior mean property to
identify the operator even at infinity, where smooth functions are
not dense for the Sobolev norm.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti
open scoped ENNReal

variable {n : ℕ} {Ω : Opens (Source (n+1))}
local notation "X" => Source (n+1)

/-- Surface Lᵖ integrability and a mean trace at every Sobolev exponent. -/
theorem IsDLSLipschitzDomain.scalarTraceExistsAt (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (p : ℝ≥0∞) [Fact (1 ≤ p)] : ScalarTraceExistsAt Ω p := by
  by_cases hp : p = ∞
  · subst p
    exact h.scalar_trace_top hb
  intro w
  refine h.charts.glue_trace hb (fun c v => ?_) w
  obtain ⟨a,ha,F,hF,hf,he⟩ := dls_flat_trace_all hp (c.pullAll p v)
  exact ⟨_,c.trace_of_slices v ha hF hf he⟩

/-- The bounded linear scalar trace on W¹ᵖ. -/
def dlsScalarTraceAt (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : W1p volume Ω p →L[ℝ] Lp ℝ p (dlsBoundaryMeasure Ω) :=
  (dls_exists_trace_operator hb (h.scalarTraceExistsAt hb p)
    (dls_scalar_trace_bound_all hb (h.scalarTraceExistsAt hb p))).choose

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The trace is attained in mean at surface-a.e. boundary point. -/
theorem dlsScalarTraceAt_mean (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (w : W1p volume Ω p) :
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) (dlsScalarTraceAt h hb p w) :=
  (dls_exists_trace_operator hb (h.scalarTraceExistsAt hb p)
    (dls_scalar_trace_bound_all hb (h.scalarTraceExistsAt hb p))).choose_spec w

/-- The interior averages of any representative identify its classical trace. -/
theorem dls_ballAverage_iff_trace_all (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    {w : W1p volume Ω p} {u a : X → ℝ}
    (hw : (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] u) :
    HasBallAverageTrace Ω (dlsBoundaryMeasure Ω) u a ↔
      (dlsScalarTraceAt h hb p w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] a := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have ht := ((dlsScalarTraceAt_mean h hb w).ballAverage (dls_ae_frontier Ω)
    ((Lp.memLp _).integrable Fact.out)).congr hw EventuallyEq.rfl
  exact ⟨fun ha => ht.unique ha,fun ha => ht.congr EventuallyEq.rfl ha⟩

/-- On functions continuous up to the boundary this operator is restriction. -/
theorem dlsScalarTraceAt_of_continuousOn (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) {w : W1p volume Ω p} {u : X → ℝ}
    (hu : ContinuousOn u (closure (Ω : Set X)))
    (hw : (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] u) :
    (dlsScalarTraceAt h hb p w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] u :=
  (dls_ballAverage_iff_trace_all h hb hw).mp
    (hasBallAverageTrace_of_continuousOn (dls_ae_frontier Ω) hu)

/-- Uniqueness even if agreement with boundary restriction is only known
on globally continuous representatives. -/
theorem dlsScalarTraceAt_unique (hp : p ≠ ∞) (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (L : W1p volume Ω p →L[ℝ] Lp ℝ p (dlsBoundaryMeasure Ω))
    (hL : ∀ (w : W1p volume Ω p) (u : X → ℝ), Continuous u →
      (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] u →
      (L w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] u) :
    L = dlsScalarTraceAt h hb p := by
  apply DFunLike.coe_injective
  apply Continuous.ext_on (dls_dense_continuous_w1p_all hp hb h.charts) L.continuous
    (dlsScalarTraceAt h hb p).continuous
  rintro w ⟨u,hu,hw⟩
  exact Lp.ext ((hL w u hu hw).trans (dlsScalarTraceAt_of_continuousOn h hb hu.continuousOn hw).symm)

/-- Compatibility with the operator used in Theorem 0.8. -/
theorem dlsScalarTraceAt_two (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) :
    dlsScalarTraceAt h hb 2 = dlsScalarTrace h hb :=
  dlsScalarTrace_unique h hb _ (fun _ _ hu hw =>
    dlsScalarTraceAt_of_continuousOn h hb hu.continuousOn hw)

end LeanGeometry.QValued
