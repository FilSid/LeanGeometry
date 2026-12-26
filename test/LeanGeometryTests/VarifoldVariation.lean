module

import LeanGeometry.Bridges.Varifold.FirstVariation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Util.AssertNoSorry

/-! Spatial weight, local variation bounds, singularity and the PaperLib curvature interface. -/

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

-- Shrink the support inside a fixed compact set. The test stays in the unit
-- ball of the uniform norm while its derivative at the atom grows arbitrarily.
private theorem dirac_unbounded_variation (hm : 0 < m) {x : E} (hx : x ∈ U)
    (P : OpenGA.Grassmannian E m) :
    ¬ HasLocallyBoundedFirstVariationOn U (Measure.dirac (x, P)) := by
  intro h
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.1.1.mem_nhds hx)
  obtain ⟨C, hC, hbound⟩ := h.2 _ (isCompact_closedBall x R) hRU
  let c := C + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos hC one_pos
  let r := min R c⁻¹
  have hr : 0 < r := lt_min hR (inv_pos.mpr hc)
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let Y (y : E) := b y • (c • (y - x))
  have hY : IsTestFieldOn (Metric.closedBall x R) Y := by
    refine ⟨b.contDiff.smul ((contDiff_id.sub contDiff_const).const_smul c),
      b.hasCompactSupport.smul_right, ?_⟩
    refine (tsupport_smul_subset_left b (fun y ↦ c • (y - x))).trans ?_
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_closedBall (min_le_left R c⁻¹)
  have hnorm (y : E) : ‖Y y‖ ≤ 1 := by
    by_cases hy : r ≤ dist y x
    · simp [Y, b.zero_of_le_dist hy]
    unfold Y
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg b.nonneg,
      abs_of_pos hc, ← dist_eq_norm]
    refine (mul_le_of_le_one_left (mul_nonneg hc.le dist_nonneg) b.le_one).trans ?_
    exact (mul_le_mul_of_nonneg_left ((not_le.mp hy).le.trans (min_le_right _ _)) hc.le).trans_eq
      (mul_inv_cancel₀ hc.ne')
  have he : Y =ᶠ[nhds x] c • (fun y ↦ y - x) := by
    filter_upwards [b.eventuallyEq_one] with y hy
    simp [Y, show b y = 1 from hy]
  have hv : firstVariation (Measure.dirac (x, P)) Y = c * m := by
    rw [firstVariation, integral_dirac, GMT.Varifold.tangentialDivergence, he.fderiv_eq,
      fderiv_const_smul_field, Pi.smul_apply, fderiv_sub_const, fderiv_fun_id,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.toLinearMap_smul, map_smul, P.trace_projection, smul_eq_mul]
  have hb := hbound Y hY hnorm
  rw [hv] at hb
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact (lt_add_one C).not_ge ((le_mul_of_one_le_right hc.le hm').trans
    ((le_abs_self _).trans hb))

example (hm : 0 < m) {x : E} (hx : x ∈ U)
    (P : OpenGA.Grassmannian E m) : ¬ IsStationaryOn U (Measure.dirac (x, P)) :=
  fun hs ↦ dirac_unbounded_variation hm hx P
    (hasOrthogonalMeanCurvatureOn_zero_iff.mpr hs).1.locallyBounded

assert_no_sorry dirac_unbounded_variation

example (hV : IsOn U V) (hX : IsTestFieldOn U X) :
    Integrable (GMT.Varifold.tangentialDivergence X) V :=
  hV.integrable_tangentialDivergence hX

example (h : HasFirstVariationDecompositionOn U V H 0 0) :
    HasMeanCurvatureOn U V H :=
  (hasFirstVariationDecompositionOn_zero_iff _).mp h

example {σ : Measure E} {ν : E → E} (h : HasFirstVariationDecompositionOn U V H σ ν) :
    HasLocallyBoundedFirstVariationOn U V :=
  h.locallyBounded

-- A boundary measure absolutely continuous with respect to the weight must vanish.
example {σ : Measure E} {ν : E → E} (h : HasFirstVariationDecompositionOn U V H σ ν)
    (hac : σ ≪ weight V) : σ = 0 ∧ HasMeanCurvatureOn U V H := by
  have hz := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac h.2.2.2.2.1
  rw [hz] at h
  exact ⟨hz, (hasFirstVariationDecompositionOn_zero_iff ν).mp h⟩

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

assert_no_sorry LeanGeometry.GMT.Varifold.IsTestFieldOn
assert_no_sorry LeanGeometry.GMT.Varifold.tangentialDivergence
assert_no_sorry LeanGeometry.GMT.Varifold.firstVariation
assert_no_sorry LeanGeometry.GMT.Varifold.HasLocallyBoundedFirstVariationOn
assert_no_sorry LeanGeometry.GMT.Varifold.HasMeanCurvatureOn
assert_no_sorry LeanGeometry.GMT.Varifold.HasFirstVariationDecompositionOn
assert_no_sorry LeanGeometry.GMT.Varifold.HasOrthogonalMeanCurvatureOn
assert_no_sorry LeanGeometry.Compat.toPaperLib
assert_no_sorry LeanGeometry.GMT.Varifold.weight
assert_no_sorry LeanGeometry.GMT.Varifold.IsOn
