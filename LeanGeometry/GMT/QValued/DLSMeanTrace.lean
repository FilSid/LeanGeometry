module

public import LeanGeometry.GMT.QValued.DLSBoundaryTrace

/-! # Scalar traces by vanishing mean absolute deviation

For the scalar trace in De Lellis–Spadaro, *Q-valued functions revisited*,
arXiv:0803.0060v4, Definition 0.7, we use an interior average formulation.
It is stable under subtraction and implies convergence of the signed
averages. The measure ν records the boundary null sets separately from
the volume null sets in the open domain.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric
open scoped Topology ENNReal

variable {m : ℕ} {Ω : Opens (Source m)} {ν : Measure (Source m)}
    {u u' v a a' b : Source m → ℝ}

/-- Interior averages of the absolute deviation from the trace value
vanish at ν-almost every boundary point. Integrability is imposed separately. -/
@[expose] def HasMeanTrace (Ω : Opens (Source m)) (ν : Measure (Source m))
    (u a : Source m → ℝ) : Prop :=
  ∀ᵐ y ∂ν, Tendsto (fun r : ℝ => ⨍ x in ball y r ∩ (Ω : Set (Source m)), |u x - a y|)
    (𝓝[>] 0) (𝓝 0)

/-- Changing the two representatives on their respective null sets
preserves the mean trace. -/
theorem HasMeanTrace.congr (h : HasMeanTrace Ω ν u a)
    (hu : u =ᵐ[volume.restrict (Ω : Set (Source m))] u') (ha : a =ᵐ[ν] a') :
    HasMeanTrace Ω ν u' a' := by
  filter_upwards [h,ha] with y hy hay
  rw [← hay]
  apply hy.congr'
  apply Eventually.of_forall
  intro r
  apply average_congr
  have he : u =ᵐ[volume.restrict (ball y r ∩ (Ω : Set (Source m)))] u' :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hu
  exact he.fun_comp (fun z => |z - a y|)

private theorem mean_abs_sub_le {s : Set (Source m)} (hfin : volume s ≠ ∞)
    (hu : IntegrableOn u s) (hv : IntegrableOn v s) (c d : ℝ) :
    (⨍ x in s, |u x - v x - (c-d)|) ≤
      (⨍ x in s, |u x - c|) + ⨍ x in s, |v x - d| := by
  have h₁ : IntegrableOn (fun x => |u x - c|) s :=
    (hu.sub (integrableOn_const (C := c) hfin)).abs
  have h₂ : IntegrableOn (fun x => |v x - d|) s :=
    (hv.sub (integrableOn_const (C := d) hfin)).abs
  rw [← setAverage_fun_add h₁ h₂, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (h₁.add h₂)
  filter_upwards with x
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

/-- Mean traces commute with taking differences of integrable functions. -/
theorem HasMeanTrace.sub (h : HasMeanTrace Ω ν u a) (h' : HasMeanTrace Ω ν v b)
    (hu : IntegrableOn u (Ω : Set (Source m))) (hv : IntegrableOn v (Ω : Set (Source m))) :
    HasMeanTrace Ω ν (fun x => u x - v x) (fun y => a y - b y) := by
  filter_upwards [h,h'] with y hy hy'
  have hsum := hy.add hy'
  rw [zero_add] at hsum
  refine squeeze_zero (fun _ => average_nonneg (fun x => abs_nonneg _)) ?_ hsum
  intro r
  exact mean_abs_sub_le ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    (hu.mono_set inter_subset_right) (hv.mono_set inter_subset_right) (a y) (b y)

/-- On the frontier the averaging sets have positive finite measure, so
vanishing mean absolute deviation forces convergence of their averages. -/
theorem HasMeanTrace.ballAverage (h : HasMeanTrace Ω ν u a)
    (hν : ∀ᵐ y ∂ν, y ∈ frontier (Ω : Set (Source m)))
    (hu : IntegrableOn u (Ω : Set (Source m))) : HasBallAverageTrace Ω ν u a := by
  refine ⟨fun _ _ _ => hu.mono_set inter_subset_right, ?_⟩
  filter_upwards [h,hν] with y hy hyΩ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hy.eventually (Iio_mem_nhds hε)] with r hr hsmall
  obtain ⟨z,hz,hzy⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hyΩ) r hr
  let s := ball y r ∩ (Ω : Set (Source m))
  have hpos : volume s ≠ 0 :=
    (isOpen_ball.inter Ω.isOpen).measure_ne_zero volume ⟨z,mem_ball'.mpr hzy,hz⟩
  have hfin : volume s ≠ ∞ := ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hc : IntegrableOn (fun _ => a y) s := integrableOn_const hfin
  have he := setAverage_fun_sub (hu.mono_set inter_subset_right) hc
  rw [setAverage_const hpos hfin] at he
  change dist (⨍ x in s, u x) (a y) < ε
  rw [Real.dist_eq, ← he]
  apply lt_of_le_of_lt _ (show (⨍ x in s, |u x - a y|) < ε from hsmall)
  rw [average_eq', average_eq']
  exact abs_integral_le_integral_abs

end LeanGeometry.QValued
