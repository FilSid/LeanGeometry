module

public import LeanGeometry.GMT.QValued.DLSBoundaryDirichlet
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith

/-! # The trace commutes with Lipschitz scalar functions

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Proposition 4.5, equation (4.11), p. 59, at exponent two.
A countable family of scalar probe traces gives convergence of the mean
matching distance to the actual boundary configuration. This single metric
estimate then controls every Lipschitz scalar function. For Sobolev traces
defined through signed averages, the upgrade uses scalar trace existence.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

variable {m Q : ℕ} {Ω : Opens (Source m)} {ν : Measure (Source m)}
  {E : Type*} [NormedAddCommGroup E] {f a : Source m → Sym E Q}
  {φ : Sym E Q → ℝ} {K : ℝ≥0}

private theorem mean_matchingDist_le_probe {s : Set (Source m)}
    (hpos : volume s ≠ 0) (hfin : volume s ≠ ∞) (A T : Sym E Q)
    (hi : IntegrableOn (fun x => matchingDist (f x) T) s) :
    (⨍ x in s, matchingDist (f x) A) ≤
      (⨍ x in s, |matchingDist (f x) T - matchingDist A T|) + 2 * matchingDist A T := by
  have hu : IntegrableOn (fun x => |matchingDist (f x) T - matchingDist A T|) s :=
    (hi.sub (integrableOn_const (C := matchingDist A T) hfin)).abs
  have hc : IntegrableOn (fun _ => 2 * matchingDist A T) s := integrableOn_const hfin
  rw [← setAverage_const hpos hfin (2 * matchingDist A T), ← setAverage_fun_add hu hc,
    setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => dist_nonneg (x := f x) (y := A))
    (hu.add hc)
  filter_upwards with x
  change matchingDist (f x) A ≤ |matchingDist (f x) T - matchingDist A T| + 2 * matchingDist A T
  have h := matchingDist_triangle (f x) T A
  rw [matchingDist_comm T A] at h
  linarith only [h, le_abs_self (matchingDist (f x) T - matchingDist A T)]

private theorem mean_lipschitz_le {s : Set (Source m)} (A : Sym E Q)
    (hi : IntegrableOn (fun x => matchingDist (f x) A) s) (hφ : LipschitzWith K φ) :
    (⨍ x in s, |φ (f x) - φ A|) ≤ K * ⨍ x in s, matchingDist (f x) A := by
  rw [← average_const_mul, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (Integrable.const_mul hi (K : ℝ))
  filter_upwards with x
  rw [← Real.dist_eq]
  exact hφ.dist_le_mul (f x) A

private theorem probe_integrable_on (hΩ : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) (T : Sym E Q) :
    IntegrableOn (fun x => matchingDist (f x) T) (Ω : Set (Source m)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact (hf.probe_memLp T).integrable (by norm_num)

private theorem lipschitz_comp_integrable (hΩ : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) (hφ : LipschitzWith K φ) :
    IntegrableOn (φ ∘ f) (Ω : Set (Source m)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let : MeasurableSpace (Sym E Q) := borel _
  let : BorelSpace (Sym E Q) := ⟨rfl⟩
  let T := Sym.replicate Q (0 : E)
  have hm : AEMeasurable (φ ∘ f) (volume.restrict (Ω : Set (Source m))) :=
    hφ.continuous.measurable.comp_aemeasurable hf.2.1
  have hc : MemLp (fun _ => |φ T|) 2 (volume.restrict (Ω : Set (Source m))) := memLp_const _
  apply MemLp.integrable (q := 2) (by norm_num)
  apply (((hf.probe_memLp T).const_mul (K : ℝ)).add hc).mono' hm.aestronglyMeasurable
  filter_upwards with x
  change ‖φ (f x)‖ ≤ K * dist (f x) T + |φ T|
  rw [← dist_zero_right, ← Real.norm_eq_abs, ← dist_zero_right]
  exact (dist_triangle _ (φ T) _).trans (add_le_add_left (hφ.dist_le_mul _ _) _)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convergence in mean to the boundary map in the matching metric.
The exceptional set works for all subsequent scalar Lipschitz tests. -/
theorem HasBoundaryTrace.metric_mean (hΩ : IsBounded (Ω : Set (Source m)))
    (hν : ∀ᵐ y ∂ν, y ∈ frontier (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) (ha : HasBoundaryTrace ν (HasMeanTrace Ω ν) f a) :
    ∀ᵐ y ∂ν, Tendsto (fun r : ℝ => ⨍ x in ball y r ∩ (Ω : Set (Source m)),
      matchingDist (f x) (a y)) (𝓝[>] 0) (𝓝 0) := by
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
  let T := TopologicalSpace.denseSeq (Sym E Q)
  have hT : DenseRange T := TopologicalSpace.denseRange_denseSeq _
  filter_upwards [hν, ae_all_iff.mpr (fun i => ha.2.2 (T i))] with y hy hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i,hi⟩ := hT.exists_dist_lt (a y) (show 0 < ε / 4 by linarith)
  filter_upwards [self_mem_nhdsWithin, (hlim i).eventually (Iio_mem_nhds (half_pos hε))]
    with r hr hsmall
  let s := ball y r ∩ (Ω : Set (Source m))
  obtain ⟨z,hz,hzy⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hy) r hr
  have hpos : volume s ≠ 0 :=
    (isOpen_ball.inter Ω.isOpen).measure_ne_zero volume ⟨z,mem_ball'.mpr hzy,hz⟩
  have hfin : volume s ≠ ∞ := ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hle := mean_matchingDist_le_probe hpos hfin (a y) (T i)
    ((probe_integrable_on hΩ hf (T i)).mono_set inter_subset_right)
  change matchingDist (a y) (T i) < ε / 4 at hi
  change (⨍ x in s, |matchingDist (f x) (T i) - matchingDist (a y) (T i)|) < ε / 2 at hsmall
  change dist (⨍ x in s, matchingDist (f x) (a y)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (average_nonneg fun x =>
    dist_nonneg (x := f x) (y := a y))]
  linarith only [hle,hi,hsmall]

/-- DLS (4.11) in the mean absolute deviation formulation. -/
theorem HasBoundaryTrace.lipschitz_mean (hΩ : IsBounded (Ω : Set (Source m)))
    (hν : ∀ᵐ y ∂ν, y ∈ frontier (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) (ha : HasBoundaryTrace ν (HasMeanTrace Ω ν) f a)
    (hφ : LipschitzWith K φ) : HasMeanTrace Ω ν (φ ∘ f) (φ ∘ a) := by
  filter_upwards [ha.metric_mean hΩ hν hf] with y hy
  have h := hy.const_mul (K : ℝ)
  rw [mul_zero] at h
  exact squeeze_zero (fun _ => average_nonneg (fun _ => abs_nonneg _))
    (fun _ => mean_lipschitz_le (a y)
      ((probe_integrable_on hΩ hf (a y)).mono_set inter_subset_right) hφ) h

/-- The signed interior averages of a Lipschitz test tend to its value on
the boundary configuration. -/
theorem HasBoundaryTrace.lipschitz_ballAverage (hΩ : IsBounded (Ω : Set (Source m)))
    (hν : ∀ᵐ y ∂ν, y ∈ frontier (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) (ha : HasBoundaryTrace ν (HasMeanTrace Ω ν) f a)
    (hφ : LipschitzWith K φ) : HasBallAverageTrace Ω ν (φ ∘ f) (φ ∘ a) :=
  (ha.lipschitz_mean hΩ hν hf hφ).ballAverage hν (lipschitz_comp_integrable hΩ hf hφ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem boundary_mean_of_sobolev (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) (hf : MemMetricSobolev Ω 2 f) (ha : HasSobolevTrace Ω f a) :
    HasBoundaryTrace (dlsBoundaryMeasure Ω) (HasMeanTrace Ω (dlsBoundaryMeasure Ω)) f a :=
  ⟨ha.1,ha.2.1,HasSobolevTrace.probe_mean_trace hΩ hex hf ha⟩

/-- The Sobolev trace is attained in mean matching distance under scalar
trace existence. No identification of the zero-trace kernel is used. -/
theorem HasSobolevTrace.metric_mean (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) (hf : MemMetricSobolev Ω 2 f) (ha : HasSobolevTrace Ω f a) :
    ∀ᵐ y ∂dlsBoundaryMeasure Ω, Tendsto (fun r : ℝ => ⨍ x in ball y r ∩ (Ω : Set (Source m)),
      matchingDist (f x) (a y)) (𝓝[>] 0) (𝓝 0) :=
  (boundary_mean_of_sobolev hΩ hex hf ha).metric_mean hΩ (dls_ae_frontier Ω) hf

/-- DLS (4.11) at p = 2 with the codimension-one boundary measure. Each
Lipschitz scalar test of the map has the corresponding trace, in both
the mean absolute deviation and the signed ball-average formulations. -/
theorem HasSobolevTrace.lipschitz_trace (hΩ : IsBounded (Ω : Set (Source m)))
    (hex : ScalarTraceExists Ω) (hf : MemMetricSobolev Ω 2 f) (ha : HasSobolevTrace Ω f a)
    (hφ : LipschitzWith K φ) :
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (φ ∘ f) (φ ∘ a) ∧
      HasBallAverageTrace Ω (dlsBoundaryMeasure Ω) (φ ∘ f) (φ ∘ a) := by
  have h := (boundary_mean_of_sobolev hΩ hex hf ha).lipschitz_mean hΩ (dls_ae_frontier Ω) hf hφ
  exact ⟨h,h.ballAverage (dls_ae_frontier Ω) (lipschitz_comp_integrable hΩ hf hφ)⟩

end LeanGeometry.QValued
