module

public import LeanGeometry.GMT.QValued.Sobolev
public import Mathlib.MeasureTheory.Integral.Average

/-! # Interior limits from vanishing mean oscillation

Metric ingredient for De Lellis–Spadaro, *Q-valued functions revisited*,
arXiv:0803.0060v4, Definition 0.7 (p. 4) and Proposition 4.5 (p. 59).
Near a fixed boundary point, finitely many scalar probes can be controlled
simultaneously by adding their normalized absolute errors. The filter below
packages this observation and is nontrivial at every boundary point of an
open set.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric
open scoped Topology ENNReal

variable {m : ℕ} {Ω : Opens (Source m)} {y : Source m}

/-- A set is large if its complement inside Ω is covered by the level set
w ≥ 1 of a nonnegative function whose averages on shrinking interior ball
intersections tend to zero. The function may depend on the set. -/
@[expose] def dlsInteriorDensity (Ω : Opens (Source m)) (y : Source m) :
    Filter (Source m) where
  sets := {s | ∃ w : Source m → ℝ, (∀ x ∈ Ω, 0 ≤ w x) ∧
    (∀ r > (0 : ℝ), IntegrableOn w (ball y r ∩ (Ω : Set (Source m)))) ∧
    Tendsto (fun r : ℝ => ⨍ x in ball y r ∩ (Ω : Set (Source m)), w x) (𝓝[>] 0) (𝓝 0) ∧
    ∀ x ∈ Ω, w x < 1 → x ∈ s}
  univ_sets := by
    refine ⟨fun _ => 0,fun _ _ => le_rfl,fun _ _ => integrableOn_zero,?_,fun _ _ _ => trivial⟩
    simp only [average_zero]
    exact tendsto_const_nhds
  sets_of_superset := by
    rintro s t ⟨w,hw,hi,ha,hs⟩ hst
    exact ⟨w,hw,hi,ha,fun x hx h => hst (hs x hx h)⟩
  inter_sets := by
    rintro s t ⟨u,hu,hi,ha,hs⟩ ⟨v,hv,hj,hb,ht⟩
    refine ⟨u+v,fun x hx => add_nonneg (hu x hx) (hv x hx),
      fun r hr => (hi r hr).add (hj r hr),?_,?_⟩
    · have hadd := ha.add hb
      rw [zero_add] at hadd
      apply hadd.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (setAverage_add (hi r hr) (hj r hr)).symm
    · intro x hx h
      exact ⟨hs x hx ((le_add_of_nonneg_right (hv x hx)).trans_lt h),
        ht x hx ((le_add_of_nonneg_left (hu x hx)).trans_lt h)⟩

/-- Every interior-density large set is nonempty at a boundary point.
Here the ball intersections have strictly positive, finite volume. -/
theorem dlsInteriorDensity_neBot (hy : y ∈ frontier (Ω : Set (Source m))) :
    (dlsInteriorDensity Ω y).NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨w,_,hi,hw,hempty⟩ := empty_mem_iff_bot.mpr h
  obtain ⟨r,hr,hsmall⟩ := (eventually_mem_nhdsWithin.and
    (hw.eventually (gt_mem_nhds zero_lt_one))).exists
  obtain ⟨x,hx,hxy⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hy) r hr
  have hpos : volume (ball y r ∩ (Ω : Set (Source m))) ≠ 0 :=
    (isOpen_ball.inter Ω.isOpen).measure_ne_zero volume ⟨x,mem_ball'.mpr hxy,hx⟩
  have hfin : volume (ball y r ∩ (Ω : Set (Source m))) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  obtain ⟨z,hz,hz'⟩ := exists_le_setAverage hpos hfin (hi r hr)
  exact hempty z hz.2 (hz'.trans_lt hsmall)

/-- Vanishing interior mean absolute error gives a limit along the density
filter. Integrability on each ball intersection suffices. -/
theorem dlsInteriorDensity_tendsto_local {u : Source m → ℝ} {a : ℝ}
    (hu : ∀ r > (0 : ℝ), IntegrableOn u (ball y r ∩ (Ω : Set (Source m))))
    (ha : Tendsto (fun r : ℝ => ⨍ x in ball y r ∩ (Ω : Set (Source m)), |u x - a|)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto u (dlsInteriorDensity Ω y) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  refine ⟨fun x => ε⁻¹ * |u x - a|,fun _ _ => mul_nonneg (inv_pos.mpr hε).le (abs_nonneg _),
    ?_,?_,?_⟩
  · intro r hr
    have hfin : volume (ball y r ∩ (Ω : Set (Source m))) ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hc : IntegrableOn (fun _ => a) (ball y r ∩ (Ω : Set (Source m))) := integrableOn_const hfin
    exact Integrable.const_mul ((hu r hr).sub hc).abs _
  · simp only [average_const_mul]
    simpa only [mul_zero] using ha.const_mul ε⁻¹
  · intro x _ hx
    change dist (u x) a < ε
    rw [Real.dist_eq]
    simpa only [mul_one] using (inv_mul_lt_iff₀ hε).mp hx

/-- Interior L¹ integrability and convergence in mean to a imply convergence
to a along the same filter for all scalar probes. -/
theorem dlsInteriorDensity_tendsto {u : Source m → ℝ} {a : ℝ}
    (hu : IntegrableOn u (Ω : Set (Source m)))
    (ha : Tendsto (fun r : ℝ => ⨍ x in ball y r ∩ (Ω : Set (Source m)), |u x - a|)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto u (dlsInteriorDensity Ω y) (𝓝 a) :=
  dlsInteriorDensity_tendsto_local (fun _ _ => hu.mono_set inter_subset_right) ha

end LeanGeometry.QValued
