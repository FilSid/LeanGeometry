module
import LeanGeometry.Compat.Brakke.PaperLib
import LeanGeometry.MeanCurvatureFlow.Brakke.Examples.Plane
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open LeanGeometry.Compat LeanGeometry.MeanCurvatureFlow.Brakke MeasureTheory Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

-- PaperLib on a disconnected set does not give a local interval flow.
-- The same nonconstant weights come from a positive-dimensional plane up to the jump.
example (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1) (P : OpenGA.Grassmannian E m) :
    let μ := (Iio (1 : ℝ)).indicator fun _ ↦ (μHE[m] : Measure E).restrict (P.plane : Set E)
    MeasureTheory.IsIntegralBrakkeFlowOn m (Icc 0 1) μ ∧
    MeasureTheory.IsIntegralBrakkeFlowOn m {0, 1} μ ∧ μ 0 ≠ 0 ∧ μ 1 = 0 ∧
    ¬ LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn m univ {0, 1} μ := by
  intro μ
  have hp : MeasureTheory.IsIntegralBrakkeFlowOn m (Icc 0 1) μ :=
    toPaperLib_brakke (disappearing_plane hm hd P ordConnected_Icc 1)
  refine ⟨hp, hp.mono ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> simp
  · simp only [μ, indicator_of_mem (show (0 : ℝ) ∈ Iio 1 from zero_lt_one)]
    rw [LeanGeometry.GMT.restrict_plane_eq_map_volume]
    intro hn
    have hx := congrArg (fun ν : Measure E ↦ ν univ) hn
    simp [Measure.map_apply measurable_subtype_coe] at hx
    exact NeZero.ne (volume : Measure P.plane) hx
  · simp [μ]
  · rintro ⟨_, _, h⟩
    have hm' := h.interval.out (show (0 : ℝ) ∈ ({0, 1} : Set ℝ) by simp)
      (show (1 : ℝ) ∈ ({0, 1} : Set ℝ) by simp)
      (show (1/2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    norm_num at hm'

-- A terminal atom agrees almost everywhere with the zero family until the final time.
-- PaperLib still rejects it, independently of all a.e. varifold and curvature choices.
example (m : ℕ) {a b : ℝ} (hab : a < b) (x : E) :
    let μ := (Ici b).indicator (fun _ ↦ Measure.dirac x)
    (μ =ᵐ[volume.restrict (Icc a b)] fun _ ↦ 0) ∧
    ¬ MeasureTheory.IsIntegralBrakkeFlowOn m (Icc a b) μ := by
  intro μ
  have hzero : μ =ᵐ[volume.restrict (Icc a b)] fun _ ↦ 0 := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact indicator_of_notMem (not_le.mpr ht.2) _
  refine ⟨hzero, fun hp ↦ ?_⟩
  obtain ⟨f, _, hc, hd, hn, h1⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (Filter.univ_mem : univ ∈ 𝓝 (x, b))
  obtain ⟨_, _, H, _, _, ht⟩ := MeasureTheory.isIntegralBrakkeFlowOn_iff.mp hp
  have hle := ht a b hab.le Subset.rfl f hd hc (fun p ↦ (hn (mem_range_self p)).1)
  have hi : (∫ t in Icc a b, ∫ y, integrand H f t y ∂μ t) = 0 := by
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hzero] with t ht'
    rw [ht', integral_zero_measure]
  have ha : μ a = 0 := indicator_of_notMem (not_le.mpr hab) _
  have hb : μ b = Measure.dirac x := indicator_of_mem (show b ∈ Ici b from le_rfl) _
  unfold integrand at hi
  rw [ha, hb, integral_zero_measure, integral_dirac, h1, hi, sub_zero] at hle
  exact one_pos.not_ge hle
