import LeanGeometry.GMT.Varifold.FirstVariation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E}

-- At an atom, test the derivative while forcing the pointwise pairing to vanish.
example (hU : IsOpen U) {x : E} (hx : x ∈ U) (P : OpenGA.Grassmannian E m) (hm : 0 < m) :
    IsOn U (Measure.dirac (x,P)) ∧
    ∀ H : E → E, ¬ HasMeanCurvatureOn U (Measure.dirac (x,P)) H := by
  have hw : weight (Measure.dirac (x,P)) = Measure.dirac x := Measure.map_dirac' measurable_fst (x, P)
  refine ⟨⟨hU, ?_, fun K _ _ ↦ ?_⟩, ?_⟩
  · rw [hw]
    simp [hx]
  · rw [hw]
    exact measure_lt_top _ _
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let Y := fun y ↦ b y • (y - x)
  have hY : IsTestFieldOn U Y := by
    refine ⟨b.contDiff.smul (contDiff_id.sub contDiff_const), b.hasCompactSupport.smul_right, ?_⟩
    exact (tsupport_smul_subset_left b (fun y ↦ y - x)).trans (by rw [b.tsupport_eq]; exact hrU)
  have he : Y =ᶠ[nhds x] (fun y ↦ y - x) := by
    filter_upwards [b.eventuallyEq_one] with y hy
    simp [Y, show b y = 1 from hy]
  have hd : fderiv ℝ Y x = ContinuousLinearMap.id ℝ E := by
    rw [he.fderiv_eq]
    exact ((hasFDerivAt_id x).sub_const x).fderiv
  have hv : firstVariation (Measure.dirac (x, P)) Y = (m : ℝ) := by
    rw [firstVariation, integral_dirac]
    simpa only [tangentialDivergence, hd, ContinuousLinearMap.comp_id] using P.trace_projection
  intro H h
  have ha := (h.2.2 hY).2
  rw [hv, hw, integral_dirac] at ha
  exact (Nat.cast_pos (α := ℝ) |>.mpr hm).ne' (by simpa [Y] using ha)
