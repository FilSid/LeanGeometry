module

import LeanGeometry.Compat.Varifold.FirstVariation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Util.AssertNoSorry

/-! Spatial weight, the zero singular part, stationarity and the PaperLib curvature interface. -/

open LeanGeometry LeanGeometry.GMT.Varifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ} {U : Set E}
  {V : Measure (E × OpenGA.Grassmannian E m)} {H X : E → E}

-- Forget the plane and keep the position. Checking total mass alone misses a reflection.
example (μ : Measure E) :
    μ = weight V ↔ ∀ A : Set E, MeasurableSet A → μ A = V (Prod.fst ⁻¹' A) := by
  constructor
  · rintro rfl A hA
    exact weight_apply V hA
  · exact fun h ↦ Measure.ext fun A hA ↦ (h A hA).trans (weight_apply V hA).symm

section
variable [BorelSpace E]

-- The identity has the right derivative but need not have compact support.
-- Localize it inside U so that the variation really tests stationarity.
example (hm : 0 < m) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (P : OpenGA.Grassmannian E m) : ¬ IsStationaryOn U (Measure.dirac (x, P)) := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let Y (y : E) := b y • y
  have hY : IsTestFieldOn U Y := by
    refine ⟨b.contDiff.smul contDiff_id, b.hasCompactSupport.smul_right, ?_⟩
    exact (tsupport_smul_subset_left b id).trans (by rw [b.tsupport_eq]; exact hrU)
  have he : Y =ᶠ[nhds x] id := by
    filter_upwards [b.eventuallyEq_one] with y hy
    simp [Y, show b y = 1 from hy]
  have hv : firstVariation (Measure.dirac (x, P)) Y = (m : ℝ) := by
    rw [firstVariation, integral_dirac]
    simpa only [GMT.Varifold.tangentialDivergence, he.fderiv_eq, fderiv_id,
      ContinuousLinearMap.comp_id] using P.trace_projection
  intro h
  exact (Nat.cast_pos (α := ℝ) |>.mpr hm).ne' (hv.symm.trans (h.2 hY))

example (hV : IsOn U V) (hX : IsTestFieldOn U X) :
    Integrable (GMT.Varifold.tangentialDivergence X) V :=
  hV.integrable_tangentialDivergence hX

example (h : HasFirstVariationDecompositionOn U V H 0 0) :
    HasMeanCurvatureOn U V H :=
  (hasFirstVariationDecompositionOn_zero_iff _).mp h

example {σ : Measure E} {ν : E → E} (h : HasFirstVariationDecompositionOn U V H σ ν) :
    HasLocallyBoundedFirstVariationOn U V :=
  h.locallyBounded

example (hU : IsOpen U) :
    GMT.Varifold.HasOrthogonalMeanCurvatureOn U (0 : Measure (E × OpenGA.Grassmannian E m)) 0 :=
  GMT.Varifold.hasOrthogonalMeanCurvatureOn_zero_iff.mpr (isStationaryOn_zero hU)

end

example [OpensMeasurableSpace E] (h : GMT.Varifold.HasOrthogonalMeanCurvatureOn U V H) :
    MeasureTheory.HasOrthogonalMeanCurvatureOn m U (Compat.toPaperLib V) H :=
  Compat.toPaperLib_curvature h

open LeanGeometry.Compat

-- Recording the projection retains the joint measure. Its spatial weight alone
-- cannot distinguish two different planes above the very same point.
example {V W : Measure (E × OpenGA.Grassmannian E m)} :
    toPaperLib V = toPaperLib W ↔ V = W :=
  measurableEmbedding_position_projection.map_injective.eq_iff

example [BorelSpace E] (x : E) {P Q : OpenGA.Grassmannian E m} (hne : P ≠ Q) :
    let V := Measure.dirac (x, P)
    let W := Measure.dirac (x, Q)
    varifoldWeight m (toPaperLib V) = varifoldWeight m (toPaperLib W) ∧
      toPaperLib V ≠ toPaperLib W := by
  intro V W
  constructor
  · rw [toPaperLib_weight, toPaperLib_weight, weight, weight,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
  · intro he
    have hd : V = W := measurableEmbedding_position_projection.map_injective he
    have hh := congrArg (fun μ : Measure (E × OpenGA.Grassmannian E m) ↦ μ {(x, P)}) hd
    simp [V, W, hne.symm] at hh

assert_no_sorry LeanGeometry.GMT.Varifold.weight_apply
assert_no_sorry LeanGeometry.GMT.Varifold.isStationaryOn_zero
assert_no_sorry LeanGeometry.Compat.measurable_position_projection
assert_no_sorry LeanGeometry.Compat.measurableEmbedding_position_projection
assert_no_sorry LeanGeometry.Compat.toPaperLib_apply
assert_no_sorry LeanGeometry.GMT.Varifold.IsOn.integrable_tangentialDivergence
assert_no_sorry LeanGeometry.GMT.Varifold.hasFirstVariationDecompositionOn_zero_iff
assert_no_sorry LeanGeometry.GMT.Varifold.hasOrthogonalMeanCurvatureOn_zero_iff
assert_no_sorry LeanGeometry.Compat.toPaperLib_firstVariation
assert_no_sorry LeanGeometry.Compat.toPaperLib_curvature
assert_no_sorry LeanGeometry.GMT.Varifold.HasFirstVariationDecompositionOn.locallyBounded
assert_no_sorry LeanGeometry.GMT.Varifold.HasMeanCurvatureOn.locallyBounded
