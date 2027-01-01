module

public import LeanGeometry.Ilmanen1995.AnnularLocalCurvatureEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting whole material components by their individual density bounds

Only the outer radius in the printed area ratio is needed here.
All sums and estimates stay in extended nonnegative reals.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ENNReal ContDiff Manifold

namespace RelativeImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)


private theorem sum_component_bounds (hR : 1 < R)
    (hsimon : ∀ x, S.position x ∈ Metric.ball y 1 →
      ENNReal.ofReal Real.pi ≤ S.area (connectedComponent x) / ENNReal.ofReal ((R-1)^2) +
        ENNReal.ofReal (1/8) * (∫⁻ z in connectedComponent x,
          ENNReal.ofReal (‖S.meanCurvature z‖^2) ∂S.area)) :
    let B := S.position ⁻¹' Metric.ball y 1
    ENNReal.ofReal (Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      S.area univ / ENNReal.ofReal ((R-1)^2) + ENNReal.ofReal (1/8) *
        (∫⁻ z, ENNReal.ofReal (‖S.meanCurvature z‖^2) ∂S.area) := by
  classical
  intro B
  let I := ConnectedComponents.mk '' B
  let A (c : ConnectedComponents M) := ConnectedComponents.mk ⁻¹' ({c} : Set (ConnectedComponents M))
  let f (z : M) := ENNReal.ofReal (‖S.meanCurvature z‖^2)
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hI : I.Finite := ((S.isCompact_preimage_closedBall hR).image
    ConnectedComponents.isQuotientMap_coe.continuous).finite_of_discrete.subset
      (image_mono (preimage_mono Metric.ball_subset_closedBall))
  have hm (c) (_ : c ∈ hI.toFinset) : MeasurableSet (A c) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    unfold A
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent.measurableSet
  have hd : Set.PairwiseDisjoint (↑hI.toFinset) A := by
    intro c _ d _ hne
    exact disjoint_left.mpr fun x hc hd ↦ hne ((show ConnectedComponents.mk x = c from hc).symm.trans hd)
  have hi (c : ConnectedComponents M) (hc : c ∈ hI.toFinset) :
      ENNReal.ofReal Real.pi ≤ S.area (A c) / ENNReal.ofReal ((R-1)^2) +
        ENNReal.ofReal (1/8) * (∫⁻ z in A c, f z ∂S.area) := by
    obtain ⟨x,hx,rfl⟩ := hI.mem_toFinset.mp hc
    unfold A
    rw [connectedComponents_preimage_singleton]
    exact hsimon x hx
  have he : ENNReal.ofReal (Real.pi * I.ncard) =
      ∑ _c ∈ hI.toFinset, ENNReal.ofReal Real.pi := by
    rw [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card I hI,ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_natCast,mul_comm]
  refine he.le.trans ((Finset.sum_le_sum hi).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← lintegral_biUnion_finset hd hm f]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← measure_biUnion_finset hd hm]
  exact add_le_add (mul_le_mul_left (measure_mono (subset_univ _)) _)
    (mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _)

omit [BorelSpace M] [FiniteDimensional ℝ E] in
private theorem annular_coefficient (hR : 1 < R) {ε : ℝ} (hε : 1 ≤ ε) (hε₃ : ε ≤ 3) :
    ENNReal.ofReal 8 * (S.area univ / ENNReal.ofReal ((R-1)^2)) ≤
      ENNReal.ofReal (24 * Real.pi * R^2 / (ε * (R-1)^2)) * S.annularAreaRatio := by
  have hRp : 0 < R := zero_lt_one.trans hR
  have hr : 0 < R-1 := sub_pos.mpr hR
  have hεp : 0 < ε := zero_lt_one.trans_le hε
  have he : S.position ⁻¹' Metric.ball y R = univ :=
    eq_univ_of_forall (fun x ↦ (S.immersion x).property)
  have h := le_iSup (fun v : {s : ℝ // 1 ≤ s ∧ s ≤ R} ↦
      S.area (S.position ⁻¹' Metric.ball y v.val) / ENNReal.ofReal (Real.pi * v.val ^ 2))
    ⟨R,hR.le,le_rfl⟩
  change S.area (S.position ⁻¹' Metric.ball y R) /
    ENNReal.ofReal (Real.pi * R^2) ≤ S.annularAreaRatio at h
  rw [he] at h
  have ha := (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top).mp h
  calc
    _ ≤ ENNReal.ofReal 8 * (S.annularAreaRatio * ENNReal.ofReal (Real.pi * R^2) /
        ENNReal.ofReal ((R-1)^2)) := by
      simp only [div_eq_mul_inv]
      gcongr
    _ = ENNReal.ofReal (8 * (Real.pi * R^2 / (R-1)^2)) * S.annularAreaRatio := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
        ENNReal.ofReal_div_of_pos (by positivity)]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ _ := by
      gcongr
      field_simp
      linarith

/-- The component count without a genus penalty. This uses only the
endpoint R of the ratio and allows infinite ambient mass or energy. -/
public theorem components_le_of_component_lower_Icc
    {ε : ℝ} (hR : 1 < R) (hε : 1 ≤ ε) (hε₃ : ε ≤ 3)
    (hsimon : ∀ x, S.position x ∈ Metric.ball y 1 →
      ENNReal.ofReal Real.pi ≤ S.area (connectedComponent x) / ENNReal.ofReal ((R-1)^2) +
        ENNReal.ofReal (1/8) * (∫⁻ z in connectedComponent x,
          ENNReal.ofReal (‖S.meanCurvature z‖^2) ∂S.area)) :
    let B := S.position ⁻¹' Metric.ball y 1
    let B' := S.position ⁻¹' Metric.ball y R
    ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) * S.annularAreaRatio := by
  intro B B'
  have he : B' = univ := eq_univ_of_forall fun x ↦ (S.immersion x).property
  rw [he,setLIntegral_univ,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  refine (mul_le_mul_right (S.sum_component_bounds hR hsimon) (ENNReal.ofReal 8)).trans ?_
  rw [mul_add,← mul_assoc (ENNReal.ofReal 8) (ENNReal.ofReal (1/8)),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),show (8:ℝ) * (1/8) = 1 by norm_num,
    ENNReal.ofReal_one,one_mul,add_comm]
  exact add_le_add le_rfl (S.annular_coefficient hR hε hε₃)

/-- The extended inequality (10) on the interval where the coefficient of
the second fundamental form has nonpositive sign, up to ε = 3.
No finiteness assumption or choice of a base point is made. -/
public theorem localCurvatureEstimate_of_component_lower_Icc
    {ε : ℝ} (hR : 1 < R) (hε : 1 ≤ ε) (hε₃ : ε ≤ 3)
    (hsimon : ∀ x, S.position x ∈ Metric.ball y 1 →
      ENNReal.ofReal Real.pi ≤ S.area (connectedComponent x) / ENNReal.ofReal ((R-1)^2) +
        ENNReal.ofReal (1/8) * (∫⁻ z in connectedComponent x,
          ENNReal.ofReal (‖S.meanCurvature z‖^2) ∂S.area)) :
    let B := S.position ⁻¹' Metric.ball y 1
    let B' := S.position ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) * (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) * S.annularAreaRatio := by
  intro B B'
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hε),zero_mul,zero_add]
  exact (S.components_le_of_component_lower_Icc hR hε hε₃ hsimon).trans
    (add_le_add (le_add_right le_rfl) le_rfl)

end RelativeImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
