module

public import LeanGeometry.Ilmanen1995.RelativeCutGeometry

/-! # Actual curvature integrals on relative regular cuts -/

namespace LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice

open Function MeasureTheory Metric Set Topology
open scoped ContDiff

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {y : E} {a R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)
  (T : ProperImmersedSurfaceSlice M (WithLp 2 (E × ℝ)))
  (hT : T.position = relativeCutGraph y a R ∘ S.position)
  (hCharts : T.charts = S.charts) (hInverse : T.inverse = S.inverse)
include hT hCharts hInverse

/-- On any measurable material set in the zero-height band, the original
and auxiliary immersions have the same restricted area, curvature energy
and mean curvature energy. The corresponding integrability conditions
also agree. -/
public theorem cutGraph_restrict_area_curvature_integrals_eq
    {K : Set M} (hK : MeasurableSet K) (hSub : K ⊆ S.position ⁻¹' ball y a) :
    T.area.restrict K = S.area.restrict K ∧
    (∫ x in K, T.secondFundamentalSq x ∂T.area) = (∫ x in K, S.secondFundamentalSq x ∂S.area) ∧
    (∫ x in K, ‖T.meanCurvature x‖ ^ 2 ∂T.area) = (∫ x in K, ‖S.meanCurvature x‖ ^ 2 ∂S.area) ∧
    (IntegrableOn T.secondFundamentalSq K T.area ↔ IntegrableOn S.secondFundamentalSq K S.area) ∧
    (IntegrableOn (fun x ↦ ‖T.meanCurvature x‖ ^ 2) K T.area ↔
      IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2) K S.area) := by
  have hArea : T.area.restrict K = S.area.restrict K := by
    simpa only [Measure.restrict_restrict_of_subset hSub] using
      congrArg (fun μ : Measure M ↦ μ.restrict K)
        (S.cutGraph_area_restrict T hT hCharts hInverse).symm
  have hCurv := S.cutGraph_curvatures_eqOn T hT hCharts hInverse
  have hA : T.secondFundamentalSq =ᵐ[S.area.restrict K] S.secondFundamentalSq :=
    (ae_restrict_mem hK).mono fun _ hx ↦ hCurv.2 (hSub hx)
  have hH : (fun x ↦ ‖T.meanCurvature x‖ ^ 2) =ᵐ[S.area.restrict K]
      (fun x ↦ ‖S.meanCurvature x‖ ^ 2) :=
    (ae_restrict_mem hK).mono fun x hx ↦ by
      change ‖T.meanCurvature x‖ ^ 2 = ‖S.meanCurvature x‖ ^ 2
      rw [hCurv.1 (hSub hx)]
      exact congrArg (· ^ 2) (orthogonalInclusion.norm_map (S.meanCurvature x))
  refine ⟨hArea,?_,?_,?_,?_⟩
  · rw [hArea]
    exact integral_congr_ae hA
  · rw [hArea]
    exact integral_congr_ae hH
  · unfold IntegrableOn
    rw [hArea]
    exact integrable_congr hA
  · unfold IntegrableOn
    rw [hArea]
    exact integrable_congr hH

/-- A true open cut at radius below the zero-height band has exactly the
same area, two curvature integrals, and their integrability on the
original material immersion and its auxiliary graph. -/
public theorem cutGraph_openBall_area_curvature_integrals_eq {r : ℝ} (ha : 0 ≤ a) (hr : r < a) :
    let K := S.position ⁻¹' ball y r
    let K' := T.position ⁻¹' ball (orthogonalInclusion y) r
    T.area K' = S.area K ∧
    (∫ x in K', T.secondFundamentalSq x ∂T.area) = (∫ x in K, S.secondFundamentalSq x ∂S.area) ∧
    (∫ x in K', ‖T.meanCurvature x‖ ^ 2 ∂T.area) = (∫ x in K, ‖S.meanCurvature x‖ ^ 2 ∂S.area) ∧
    (IntegrableOn T.secondFundamentalSq K' T.area ↔ IntegrableOn S.secondFundamentalSq K S.area) ∧
    (IntegrableOn (fun x ↦ ‖T.meanCurvature x‖ ^ 2) K' T.area ↔
      IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2) K S.area) := by
  dsimp only
  rw [(S.cutGraph_preimages_eq T hT ha hr.le).1]
  have hMeas : MeasurableSet (S.position ⁻¹' ball y r) :=
    (Metric.isOpen_ball.preimage S.continuous_position).measurableSet
  obtain ⟨hArea,hA,hH,hIntA,hIntH⟩ := S.cutGraph_restrict_area_curvature_integrals_eq
    T hT hCharts hInverse hMeas (preimage_mono (ball_subset_ball hr.le))
  refine ⟨?_,hA,hH,hIntA,hIntH⟩
  simpa only [Measure.restrict_apply_univ] using congrArg (fun μ : Measure M ↦ μ univ) hArea

/-- A true closed cut strictly inside the zero-height band gives identical
curvature energies and area. The strict depth places the whole material
sphere in the region of equality as well. -/
public theorem cutGraph_closedBall_area_curvature_integrals_eq {r : ℝ} (ha : 0 ≤ a) (hr : r < a) :
    let K := S.position ⁻¹' closedBall y r
    let K' := T.position ⁻¹' closedBall (orthogonalInclusion y) r
    T.area K' = S.area K ∧
    (∫ x in K', T.secondFundamentalSq x ∂T.area) = (∫ x in K, S.secondFundamentalSq x ∂S.area) ∧
    (∫ x in K', ‖T.meanCurvature x‖ ^ 2 ∂T.area) = (∫ x in K, ‖S.meanCurvature x‖ ^ 2 ∂S.area) ∧
    (IntegrableOn T.secondFundamentalSq K' T.area ↔ IntegrableOn S.secondFundamentalSq K S.area) ∧
    (IntegrableOn (fun x ↦ ‖T.meanCurvature x‖ ^ 2) K' T.area ↔
      IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2) K S.area) := by
  dsimp only
  rw [(S.cutGraph_preimages_eq T hT ha hr.le).2.1]
  have hMeas : MeasurableSet (S.position ⁻¹' closedBall y r) :=
    (isClosed_closedBall.preimage S.continuous_position).measurableSet
  obtain ⟨hArea,hA,hH,hIntA,hIntH⟩ := S.cutGraph_restrict_area_curvature_integrals_eq
    T hT hCharts hInverse hMeas (preimage_mono (closedBall_subset_ball hr))
  refine ⟨?_,hA,hH,hIntA,hIntH⟩
  simpa only [Measure.restrict_apply_univ] using congrArg (fun μ : Measure M ↦ μ univ) hArea

end LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice
