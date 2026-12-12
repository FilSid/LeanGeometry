module

public import LeanGeometry.GMT.QValued.DLSSobolevTrace
import LeanGeometry.GMT.QValued.DLSTraceDensity
public import LeanGeometry.GMT.QValued.DLSTraceNorm

/-! # Identification with the classical scalar Sobolev trace

On a bounded Lipschitz open set, interior ball averages realize the unique
continuous linear extension of boundary restriction. Consequently the
definition of Q-valued trace by averages agrees with the scalar trace
operator formulation of De Lellis–Spadaro, Definition 0.7, for p = 2.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti
open scoped ENNReal

section Operator

variable {m : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem value_integrable (hb : IsBounded (Ω : Set (Source m)))
    (w : W1p volume Ω p) : IntegrableOn (W1p.valueL w) (Ω : Set (Source m)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (Lp.memLp _).integrable Fact.out

/-- A norm estimate and scalar existence give a unique trace on each
Sobolev class, assembled into a continuous linear operator. -/
theorem dls_exists_trace_operator (hb : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExistsAt Ω p)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : W1p volume Ω p) (a : Lp ℝ p (dlsBoundaryMeasure Ω)),
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a → ‖a‖ ≤ C * ‖w‖) :
    ∃ L : W1p volume Ω p →L[ℝ] Lp ℝ p (dlsBoundaryMeasure Ω),
      ∀ w, HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) (L w) := by
  let F (w : W1p volume Ω p) := (hex w).choose_spec.1.toLp (hex w).choose
  have ht (w : W1p volume Ω p) :
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) (F w) :=
    (hex w).choose_spec.2.congr EventuallyEq.rfl (hex w).choose_spec.1.coeFn_toLp.symm
  have he (w : W1p volume Ω p) (a : Lp ℝ p (dlsBoundaryMeasure Ω))
      (ha : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a) : F w = a :=
    Lp.ext (((ht w).ballAverage (dls_ae_frontier Ω) (value_integrable hb w)).unique
      (ha.ballAverage (dls_ae_frontier Ω) (value_integrable hb w)))
  have hsm (c : ℝ) (w : W1p volume Ω p) : F (c • w) = c • F w :=
    he _ _ (dls_scalar_trace_smul c (ht w))
  have hsub (u v : W1p volume Ω p) : F (u - v) = F u - F v := by
    apply he
    rw [map_sub]
    exact ((ht u).sub (ht v) (value_integrable hb u) (value_integrable hb v)).congr
      (Lp.coeFn_sub _ _).symm (Lp.coeFn_sub _ _).symm
  let L : W1p volume Ω p →ₗ[ℝ] Lp ℝ p (dlsBoundaryMeasure Ω) :=
    { toFun := F
      map_add' := by
        intro u v
        have huv := hsub (u + v) v
        rw [add_sub_cancel_right] at huv
        exact (eq_sub_iff_add_eq.mp huv).symm
      map_smul' := hsm }
  obtain ⟨C,_,hC⟩ := hbound
  exact ⟨L.mkContinuous C (fun w => hC w _ (ht w)),ht⟩

private theorem exists_trace_operator (hb : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) :
    ∃ L : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (dlsBoundaryMeasure Ω),
      ∀ w, HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) (L w) :=
  dls_exists_trace_operator (p := 2) hb hex (dls_scalar_trace_bound hb hex)

end Operator

variable {n : ℕ} {Ω : Opens (Source (n+1))}
local notation "X" => Source (n+1)

/-- The scalar Sobolev trace, as a bounded linear operator on W¹,². -/
def dlsScalarTrace (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (dlsBoundaryMeasure Ω) :=
  (exists_trace_operator hb (h.scalarTraceExists hb)).choose

/-- The scalar trace is attained in mean at surface-a.e. boundary point. -/
theorem dlsScalarTrace_mean (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (w : W1p volume Ω 2) :
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) (dlsScalarTrace h hb w) :=
  (exists_trace_operator hb (h.scalarTraceExists hb)).choose_spec w

/-- The interior averages of any representative identify its classical trace. -/
theorem dls_ballAverage_iff_trace (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    {w : W1p volume Ω 2} {u a : X → ℝ}
    (hw : (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] u) :
    HasBallAverageTrace Ω (dlsBoundaryMeasure Ω) u a ↔
      (dlsScalarTrace h hb w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] a := by
  have ht := ((dlsScalarTrace_mean h hb w).ballAverage (dls_ae_frontier Ω)
    (value_integrable hb w)).congr hw EventuallyEq.rfl
  exact ⟨fun ha => ht.unique ha,fun ha => ht.congr EventuallyEq.rfl ha⟩

/-- On functions continuous up to the boundary this operator is restriction. -/
theorem dlsScalarTrace_of_continuousOn (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) {w : W1p volume Ω 2} {u : X → ℝ}
    (hu : ContinuousOn u (closure (Ω : Set X)))
    (hw : (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] u) :
    (dlsScalarTrace h hb w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] u :=
  (dls_ballAverage_iff_trace h hb hw).mp
    (hasBallAverageTrace_of_continuousOn (dls_ae_frontier Ω) hu)

/-- Uniqueness even if agreement with boundary restriction is only known
on globally continuous representatives. -/
theorem dlsScalarTrace_unique (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (L : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (dlsBoundaryMeasure Ω))
    (hL : ∀ (w : W1p volume Ω 2) (u : X → ℝ), Continuous u →
      (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] u →
      (L w : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] u) :
    L = dlsScalarTrace h hb := by
  apply DFunLike.coe_injective
  apply Continuous.ext_on (dls_dense_continuous_w1p hb h.charts) L.continuous
    (dlsScalarTrace h hb).continuous
  rintro w ⟨u,hu,hw⟩
  exact Lp.ext ((hL w u hu hw).trans (dlsScalarTrace_of_continuousOn h hb hu.continuousOn hw).symm)

/-- The kernel of the continuous linear operator is the closure of test functions. -/
theorem dlsScalarTrace_ker (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X)) :
    LinearMap.ker (dlsScalarTrace h hb).toLinearMap = w1p0Submodule volume Ω 2 := by
  ext w
  change dlsScalarTrace h hb w = 0 ↔ w ∈ w1p0Submodule volume Ω 2
  rw [← h.scalarTraceKernel hb w]
  constructor
  · intro hz
    have ht := dlsScalarTrace_mean h hb w
    rw [hz] at ht
    exact ht.congr EventuallyEq.rfl (Lp.coeFn_zero ℝ 2 _)
  · intro hz
    apply Lp.ext
    exact ((dls_ballAverage_iff_trace h hb (w := w) EventuallyEq.rfl).mp
      (hz.ballAverage (dls_ae_frontier Ω) (value_integrable hb w))).trans (Lp.coeFn_zero ℝ 2 _).symm

/-- Finiteness of surface measure follows by tracing the constant one. -/
theorem IsDLSLipschitzDomain.finite_boundary (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) : IsFiniteMeasure (dlsBoundaryMeasure Ω) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let w : W1p volume Ω 2 := W1p.const 1
  have hw : (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] fun _ => (1 : ℝ) := by
    rw [W1p.valueL_apply,W1p.value_const]
    exact Lp.coeFn_const _ _ _
  have ht := dlsScalarTrace_of_continuousOn h hb continuousOn_const hw
  have hp := (Lp.memLp _).ae_eq ht
  exact ⟨((memLp_const_iff (by norm_num) (by norm_num)).mp hp).resolve_left one_ne_zero⟩

attribute [local instance] matchingMetric
local instance traceMatchingBorel (Q : ℕ) (E : Type*) [NormedAddCommGroup E] :
    MeasurableSpace (Sym E Q) := borel _

/-- Definition 0.7 using the classical scalar trace for every configuration T.
The exceptional surface-null set may depend on T. -/
theorem dls_sobolev_trace_iff_probes (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) {Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f a : X → Sym E Q} (hf : MemMetricSobolev Ω 2 f) :
    HasSobolevTrace Ω f a ↔ AEMeasurable a (dlsBoundaryMeasure Ω) ∧
      (∀ T, MemLp (fun x => matchingDist (a x) T) 2 (dlsBoundaryMeasure Ω)) ∧
      ∀ T, (dlsScalarTrace h hb (dlsProbeW1p hf T) : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω]
        fun x => matchingDist (a x) T := by
  exact and_congr_right' (and_congr_right' (forall_congr' (fun T =>
    dls_ballAverage_iff_trace h hb (dlsProbeW1p_value hf T))))

/-- For a representative continuous on the closure, the Q-valued trace
is exactly the a.e. boundary restriction. -/
theorem IsDLSLipschitzDomain.trace_iff_continuousOn (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) {Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f g a : X → Sym E Q}
    (hg : ContinuousOn g (closure (Ω : Set X)))
    (he : f =ᵐ[volume.restrict (Ω : Set X)] g) :
    HasSobolevTrace Ω f a ↔ a =ᵐ[dlsBoundaryMeasure Ω] g := by
  let := h.finite_boundary hb
  exact hasBoundaryTrace_ballAverage_iff hb (dls_ae_frontier Ω) hg he

end LeanGeometry.QValued
