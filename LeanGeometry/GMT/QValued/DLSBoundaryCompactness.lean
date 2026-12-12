module

public import LeanGeometry.GMT.QValued.DLSZeroBoundary

/-! # Fixed boundary data and the two scalar trace implications

The variational minimizer actually attains the prescribed boundary value
as soon as scalar traces in mean exist. For compactness and minimality
against *all* maps of a given boundary value we use the remaining scalar
implication, approximation of a zero-trace function by test functions.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti
open scoped Topology
variable {m Q : ℕ} {Ω : Opens (Source m)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f g a : Source m → Sym E Q}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The variational trace class preserves every prescribed boundary map.
Only existence of scalar traces in mean is required. -/
theorem SameSobolevTrace.hasSobolevTrace (hfg : SameSobolevTrace Ω f g)
    (hΩ : IsBounded (Ω : Set (Source m))) (hex : ScalarTraceExists Ω)
    (hf : MemMetricSobolev Ω 2 f) (hg : MemMetricSobolev Ω 2 g)
    (ha : HasSobolevTrace Ω g a) : HasSobolevTrace Ω f a := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  refine ⟨ha.1,ha.2.1,fun T => ?_⟩
  have hw := (sameSobolevTrace_iff_probe_sub_mem hg hf).mp hfg.symm T
  have hz := dls_zero_mean_trace hΩ hex hw
  have he := (Lp.coeFn_sub _ _).trans ((dlsProbeW1p_value hg T).sub (dlsProbeW1p_value hf T))
  rw [map_sub] at hz
  have hdiff := hz.congr he EventuallyEq.rfl
  have hv := ha.probe_mean_trace hΩ hex hg T
  have hfi := (hf.probe_memLp T).integrable (by norm_num)
  have hgi := (hg.probe_memLp T).integrable (by norm_num)
  have hmean : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (fun x => matchingDist (f x) T)
      (fun y => matchingDist (a y) T) := by
    simpa only [Pi.zero_apply,Pi.sub_apply,sub_zero,sub_sub_cancel] using
      hv.sub hdiff hgi (hgi.sub hfi)
  exact hmean.ballAverage (dls_ae_frontier Ω) hfi

/-- The variational notion of Dir-minimality and the boundary comparison
in Definition 0.7 agree when the scalar trace theorems hold. -/
theorem isDirMinimizing_iff_trace_comparison
    (hΩ : IsBounded (Ω : Set (Source m))) (hex : ScalarTraceExists Ω)
    (hzero : ∀ w : W1p volume Ω 2, HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0 →
      w ∈ w1p0Submodule volume Ω 2)
    {D : ℝ} (hf : HasDirichletEnergy Ω f D) (ha : HasSobolevTrace Ω f a) :
    IsDirMinimizing Ω f ↔ ∀ (v : Source m → Sym E Q) (e : ℝ),
      HasDirichletEnergy Ω v e → HasSobolevTrace Ω v a → D ≤ e := by
  constructor
  · rintro ⟨D',hD',hm⟩ v e hv ht
    exact (hf.unique hD').trans_le (hm v e hv
      ((sameSobolevTrace_iff_boundary hΩ hex (scalarTraceKernel_of_zero_mem hΩ hex hzero)
        hv.1 hf.1 ht ha).mpr EventuallyEq.rfl))
  · exact fun h => ⟨D,hf,fun v e hv ht => h v e hv (ht.hasSobolevTrace hΩ hex hv.1 hf.1 ha)⟩

variable [NeZero m]

/-- Sequential closedness in Proposition 2.10 for the actual trace at p = 2,
assuming the two scalar inputs. The limit is the given weak limit. -/
theorem dls_boundary_trace_closed (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω)
    (hzero : ∀ w : W1p volume Ω 2, HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0 →
      w ∈ w1p0Submodule volume Ω 2)
    {u : ℕ → Source m → Sym E Q} {d : ℕ → ℝ} {M : ℝ}
    (hu : ∀ n, HasDirichletEnergy Ω (u n) (d n)) (hd : ∀ n, d n ≤ M)
    (ht : ∀ n, HasSobolevTrace Ω (u n) a) (hf : MemMetricSobolev Ω 2 f)
    (hlim : Tendsto (fun k => eLpNorm (fun x => matchingDist (u k x) (f x)) 2
      (volume.restrict (Ω : Set (Source m)))) atTop (𝓝 0)) :
    HasSobolevTrace Ω f a := by
  have hker := scalarTraceKernel_of_zero_mem hΩ hex hzero
  have hs (n : ℕ) : SameSobolevTrace Ω (u n) (u 0) :=
    (sameSobolevTrace_iff_boundary hΩ hex hker (hu n).1 (hu 0).1 (ht n) (ht 0)).mpr
      EventuallyEq.rfl
  exact (dls_fixed_trace_closed hΩ (hu 0).1 hu hd hs hf hlim).hasSobolevTrace
    hΩ hex hf (hu 0).1 (ht 0)

/-- Under scalar trace existence, the minimizer produced by the direct
method attains the actual trace of the data. The comparison class in
`IsDirMinimizing` is still the variational one. -/
theorem dls_dirichlet_attains_trace (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) (hg : MemMetricSobolev Ω 2 g) :
    ∃ (f a : Source m → Sym E Q), MemMetricSobolev Ω 2 f ∧ SameSobolevTrace Ω f g ∧
      HasSobolevTrace Ω g a ∧ HasSobolevTrace Ω f a ∧ IsDirMinimizing Ω f := by
  obtain ⟨f,hf,hfg,hmin⟩ := dls_dirichlet_exists hΩ hg
  obtain ⟨a,ha,_⟩ := dls_sobolev_trace_exists hΩ hex hg
  exact ⟨f,a,hf,hfg,ha,hfg.hasSobolevTrace hΩ hex hf hg ha,hmin⟩

/-- Compactness for an energy-bounded sequence with a common actual trace.
It suffices that scalar traces exist and scalar zero traces admit approximation. -/
theorem dls_boundary_compactness (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω)
    (hzero : ∀ w : W1p volume Ω 2, HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0 →
      w ∈ w1p0Submodule volume Ω 2)
    {u : ℕ → Source m → Sym E Q} {d : ℕ → ℝ} {M : ℝ}
    (hu : ∀ n, HasDirichletEnergy Ω (u n) (d n)) (hd : ∀ n, d n ≤ M)
    (ht : ∀ n, HasSobolevTrace Ω (u n) a) :
    ∃ (φ : ℕ → ℕ) (F : Source m → Sym E Q) (D : ℝ), StrictMono φ ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (u (φ k) x) (F x)) 2
        (volume.restrict (Ω : Set (Source m)))) atTop (𝓝 0) ∧
      HasDirichletEnergy Ω F D ∧ HasSobolevTrace Ω F a ∧ D ≤ liminf d atTop := by
  have hker := scalarTraceKernel_of_zero_mem hΩ hex hzero
  have hs (n : ℕ) : SameSobolevTrace Ω (u n) (u 0) :=
    (sameSobolevTrace_iff_boundary hΩ hex hker (hu n).1 (hu 0).1 (ht n) (ht 0)).mpr
      EventuallyEq.rfl
  obtain ⟨φ,F,D,hφ,hl,hD,hT,hE⟩ := dls_fixed_trace_compactness hΩ (hu 0).1 hu hd hs
  exact ⟨φ,F,D,hφ,hl,hD,hT.hasSobolevTrace hΩ hex hD.1 (hu 0).1 (ht 0),hE⟩

/-- Boundary-value version of Theorem 0.8 reduced to scalar trace existence
and the single remaining scalar approximation implication. -/
theorem dls_dirichlet_of_zero_approximation (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω)
    (hzero : ∀ w : W1p volume Ω 2, HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0 →
      w ∈ w1p0Submodule volume Ω 2)
    (hg : MemMetricSobolev Ω 2 g) :
    ∃ (f a : Source m → Sym E Q) (D : ℝ), HasSobolevTrace Ω g a ∧ HasSobolevTrace Ω f a ∧
      HasDirichletEnergy Ω f D ∧ ∀ (v : Source m → Sym E Q) (e : ℝ),
        HasDirichletEnergy Ω v e → HasSobolevTrace Ω v a → D ≤ e :=
  dls_dirichlet_boundary_of_scalar_trace hΩ hex (scalarTraceKernel_of_zero_mem hΩ hex hzero) hg

end LeanGeometry.QValued
