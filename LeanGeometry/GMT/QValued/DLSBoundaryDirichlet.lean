module

public import LeanGeometry.GMT.QValued.DLSBoundaryReconstruction
public import LeanGeometry.GMT.QValued.DLSDirichlet
public import LeanGeometry.GMT.QValued.DLSInteriorDensity
public import LeanGeometry.GMT.QValued.DLSMeanTrace
public import LeanGeometry.GMT.QValued.DLSProbeSobolev
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Boundary values in the Q-valued Dirichlet problem

De Lellis–Spadaro, Definition 0.7, Proposition 2.10 and Theorem 0.8.
We reduce the boundary-value statement at p = 2 to two scalar results on
the domain. The hypotheses concern real W¹,² functions only. The boundary
measure is codimension-one Hausdorff measure restricted to the frontier.
Boundary values are taken by limits of interior ball averages.

The scalar existence result alone gives a measurable Q-valued trace.
The scalar kernel identity then identifies the variational quotient, so
the direct method gives a minimizer with these boundary values.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti
open scoped Topology
attribute [local instance] matchingMetric

variable {m Q : ℕ} {Ω : Opens (Source m)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f g a b : Source m → Sym E Q}

/-- Surface measure for Definition 0.7. A constant rescaling gives the same
a.e. classes and the same square-integrability condition. -/
@[expose] def dlsBoundaryMeasure (Ω : Opens (Source m)) : Measure (Source m) :=
  (μH[(m : ℝ) - 1]).restrict (frontier (Ω : Set (Source m)))

theorem dls_ae_frontier (Ω : Opens (Source m)) :
    ∀ᵐ y ∂dlsBoundaryMeasure Ω, y ∈ frontier (Ω : Set (Source m)) :=
  ae_restrict_mem isClosed_frontier.measurableSet

/-- The scalar L² trace existence statement, with convergence in mean. -/
@[expose] def ScalarTraceExists (Ω : Opens (Source m)) : Prop :=
  ∀ w : W1p volume Ω 2, ∃ u : Source m → ℝ, MemLp u 2 (dlsBoundaryMeasure Ω) ∧
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) u

/-- The scalar zero-trace characterization. This is a separate domain
hypothesis, with no Q-valued parameters or compactness requirements. -/
@[expose] def ScalarTraceKernel (Ω : Opens (Source m)) : Prop :=
  ∀ w : W1p volume Ω 2, HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0 ↔
    w ∈ w1p0Submodule volume Ω 2

/-- Definition 0.7 at exponent two, realized using scalar interior ball averages. -/
@[expose] def HasSobolevTrace (Ω : Opens (Source m)) (f a : Source m → Sym E Q) : Prop :=
  HasBoundaryTrace (dlsBoundaryMeasure Ω) (HasBallAverageTrace Ω (dlsBoundaryMeasure Ω)) f a

theorem HasSobolevTrace.unique (ha : HasSobolevTrace Ω f a) (hb : HasSobolevTrace Ω f b) :
    a =ᵐ[dlsBoundaryMeasure Ω] b := HasBoundaryTrace.ballAverage_unique ha hb

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem probe_integrable (hΩ : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) (T : Sym E Q) :
    IntegrableOn (fun x => matchingDist (f x) T) (Ω : Set (Source m)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact (hf.probe_memLp T).integrable (by norm_num)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem exists_probe_mean_trace (hex : ScalarTraceExists Ω)
    (hf : MemMetricSobolev Ω 2 f) (T : Sym E Q) :
    ∃ u : Source m → ℝ, MemLp u 2 (dlsBoundaryMeasure Ω) ∧
      HasMeanTrace Ω (dlsBoundaryMeasure Ω) (fun x => matchingDist (f x) T) u := by
  obtain ⟨u,hu,ht⟩ := hex (dlsProbeW1p hf T)
  exact ⟨u,hu,ht.congr (dlsProbeW1p_value hf T) EventuallyEq.rfl⟩

/-- The scalar traces determine an actual Q-valued L² boundary map. At
almost every boundary point the whole map has an interior density limit. -/
theorem dls_sobolev_trace_exists (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) (hf : MemMetricSobolev Ω 2 f) :
    ∃ a, HasSobolevTrace Ω f a ∧
      ∀ᵐ y ∂dlsBoundaryMeasure Ω, Tendsto f (dlsInteriorDensity Ω y) (𝓝 (a y)) := by
  choose u hu ht using exists_probe_mean_trace hex hf
  have hn := (dls_ae_frontier Ω).mono fun _ hy => dlsInteriorDensity_neBot hy
  have hlim (T : Sym E Q) : ∀ᵐ y ∂dlsBoundaryMeasure Ω,
      Tendsto (fun x => matchingDist (f x) T) (dlsInteriorDensity Ω y) (𝓝 (u T y)) :=
    (ht T).mono fun _ hy => dlsInteriorDensity_tendsto (probe_integrable hΩ hf T) hy
  obtain ⟨a,hm,ha,hf'⟩ := dls_boundary_reconstruction _ _ hn f
    (fun T => ⟨u T,hu T,hlim T⟩)
  refine ⟨a,⟨hm,ha,fun T => ?_⟩,hf'⟩
  have he : u T =ᵐ[dlsBoundaryMeasure Ω] fun y => matchingDist (a y) T := by
    filter_upwards [hn,hlim T,hf'] with y hy h₁ h₂
    exact tendsto_nhds_unique h₁ (h₂.dist (tendsto_const_nhds (x := T)))
  exact ((ht T).congr EventuallyEq.rfl he).ballAverage
    (dls_ae_frontier Ω) (probe_integrable hΩ hf T)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The scalar existence theorem upgrades each signed probe trace to convergence in mean. -/
theorem HasSobolevTrace.probe_mean_trace (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) (hf : MemMetricSobolev Ω 2 f) (ha : HasSobolevTrace Ω f a)
    (T : Sym E Q) : HasMeanTrace Ω (dlsBoundaryMeasure Ω)
      (fun x => matchingDist (f x) T) (fun y => matchingDist (a y) T) := by
  obtain ⟨u,_,hu⟩ := exists_probe_mean_trace hex hf T
  have hb := hu.ballAverage (dls_ae_frontier Ω) (probe_integrable hΩ hf T)
  exact hu.congr EventuallyEq.rfl (hb.unique (ha.2.2 T))

/-- Under the two scalar trace theorems, equality in the variational
quotient is equivalent to equality a.e. on the boundary. -/
theorem sameSobolevTrace_iff_boundary (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) (hker : ScalarTraceKernel Ω)
    (hf : MemMetricSobolev Ω 2 f) (hg : MemMetricSobolev Ω 2 g)
    (ha : HasSobolevTrace Ω f a) (hb : HasSobolevTrace Ω g b) :
    SameSobolevTrace Ω f g ↔ a =ᵐ[dlsBoundaryMeasure Ω] b := by
  rw [sameSobolevTrace_iff_probe_sub_mem hf hg,boundary_ae_eq_iff_probes]
  apply forall_congr'
  intro T
  let w := dlsProbeW1p hf T - dlsProbeW1p hg T
  have he : (W1p.valueL w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))]
      fun x => matchingDist (f x) T - matchingDist (g x) T := by
    dsimp [w]
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((dlsProbeW1p_value hf T).sub (dlsProbeW1p_value hg T))
  have ht := ((HasSobolevTrace.probe_mean_trace hΩ hex hf ha T).sub (HasSobolevTrace.probe_mean_trace hΩ hex hg hb T)
    (probe_integrable hΩ hf T) (probe_integrable hΩ hg T)).congr he.symm EventuallyEq.rfl
  rw [← hker w]
  constructor
  · intro hz
    let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
      isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
    have hw : IntegrableOn (W1p.valueL w) (Ω : Set (Source m)) :=
      (Lp.memLp _).integrable (by norm_num)
    have hu := (ht.ballAverage (dls_ae_frontier Ω) hw).unique
      (hz.ballAverage (dls_ae_frontier Ω) hw)
    filter_upwards [hu] with y hy using sub_eq_zero.mp hy
  · intro hab
    apply ht.congr EventuallyEq.rfl
    filter_upwards [hab] with y hy using sub_eq_zero.mpr hy

/-- Theorem 0.8 with actual boundary data, conditional only on scalar
trace existence and the scalar zero-trace characterization on this domain.
The conclusion compares against every competitor with the same boundary map. -/
theorem dls_dirichlet_boundary_of_scalar_trace [NeZero m]
    (hΩ : IsBounded (Ω : Set (Source m))) (hex : ScalarTraceExists Ω)
    (hker : ScalarTraceKernel Ω) (hg : MemMetricSobolev Ω 2 g) :
    ∃ (f a : Source m → Sym E Q) (D : ℝ), HasSobolevTrace Ω g a ∧ HasSobolevTrace Ω f a ∧
      HasDirichletEnergy Ω f D ∧ ∀ (v : Source m → Sym E Q) (e : ℝ),
        HasDirichletEnergy Ω v e → HasSobolevTrace Ω v a → D ≤ e := by
  obtain ⟨f,hf,he,D,hD,hmin⟩ := dls_dirichlet_exists hΩ hg
  obtain ⟨a,ha,_⟩ := dls_sobolev_trace_exists hΩ hex hg
  obtain ⟨b,hb,_⟩ := dls_sobolev_trace_exists hΩ hex hf
  have hba := (sameSobolevTrace_iff_boundary hΩ hex hker hf hg hb ha).mp he
  have hfa : HasSobolevTrace Ω f a := by
    refine ⟨ha.1,ha.2.1,fun T => ?_⟩
    exact (hb.2.2 T).congr EventuallyEq.rfl (boundary_ae_eq_iff_probes.mp hba T)
  refine ⟨f,a,D,ha,hfa,hD,fun v e hv hv' => hmin v e hv ?_⟩
  exact (sameSobolevTrace_iff_boundary hΩ hex hker hv.1 hf hv' hfa).mpr EventuallyEq.rfl

end LeanGeometry.QValued
