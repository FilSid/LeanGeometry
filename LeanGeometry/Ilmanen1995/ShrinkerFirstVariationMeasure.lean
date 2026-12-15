module

public import LeanGeometry.Ilmanen1995.SpatialShrinkerEvolution
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import all LeanGeometry.Ilmanen1995.SpatialShrinkerEvolution
import all LeanGeometry.Ilmanen1995.MaterialFirstVariationTotalVariation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Local vector measures for the first variation of the limiting flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The generalized mean curvature in (15) represents the first
variation as a local vector measure. Its exact variation is the
restriction of a single absolutely continuous Radon measure on space. -/
public theorem HasRectifiableShrinkerEvolution.firstVariation_measure
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ}
    {P : ℝ → E → SurfacePlane E} (h : HasRectifiableShrinkerEvolution W ν θ P)
    {t : ℝ} (ht : t < 0) :
    let H (x : E) := weakShrinkerLiftedMeanCurvature t (x,P t x)
    let σ := (ν t).withDensity (fun x ↦ ‖H x‖ₑ)
    σ.Regular ∧ σ ≪ ν t ∧
    ∀ U : Set E, MeasurableSet U → IsCompact (closure U) →
      let δ := ((ν t).restrict U).withDensityᵥ (fun x ↦ -H x)
      IntegrableOn H U (ν t) ∧ δ.variation = σ.restrict U ∧
      ∀ Y : E → E, ContDiff ℝ 1 Y → tsupport Y ⊆ U →
        δ.Integrable Y ∧ (∫ x, surfaceVarifoldDivergence Y (x,P t x) ∂ν t) =
          ∫ᵛ x, Y x ∂[innerSL ℝ; δ] := by
  intro H σ
  obtain ⟨hν,_,_,_,hHm,_,_,hv,_⟩ := h.2 t ht
  let : (ν t).Regular := hν
  have hP : Measurable (P t) := h.1.comp (measurable_const.prodMk measurable_id)
  have hc : Continuous (weakShrinkerLiftedMeanCurvature (E := E) t) :=
    continuous_const.smul continuous_surfaceVarifoldNormalPosition
  have hH (K : Set E) (hK : IsCompact K) : IntegrableOn H K (ν t) :=
    (integrable_norm_iff hHm.aestronglyMeasurable).mp
      (integrableOn_tangent_graph hP hK hc.norm)
  let : IsFiniteMeasureOnCompacts σ := ⟨fun K hK ↦ by
    rw [show σ = _ from rfl,withDensity_apply _ hK.measurableSet]
    exact (hH _ hK).hasFiniteIntegral⟩
  refine ⟨inferInstance,withDensity_absolutelyContinuous _ _,?_⟩
  intro U hU hk δ
  have hI : IntegrableOn H U (ν t) := (hH _ hk).mono_set subset_closure
  have hN : Integrable (fun x ↦ -H x) ((ν t).restrict U) := hI.neg
  have hvU : δ.variation = σ.restrict U := by
    simp only [δ,σ,Measure.variation_withDensityᵥ hN,eNorm_neg,restrict_withDensity hU]
  refine ⟨hI,hvU,fun Y hY hYS ↦ ?_⟩
  have hYc : HasCompactSupport Y := hk.of_isClosed_subset (isClosed_tsupport Y)
    (hYS.trans subset_closure)
  have hYi : δ.Integrable Y := by
    change Integrable Y δ.variation
    rw [hvU]
    exact (hY.continuous.integrable_of_hasCompactSupport hYc).integrableOn
  refine ⟨hYi,?_⟩
  rw [(hv Y hY hYc).2.2]
  unfold δ
  rw [ProperImmersedSurfaceSlice.inner_integral_withDensity_vector _ hN hYi]
  have he (x : E) : ⟪Y x,-H x⟫_ℝ = -⟪H x,Y x⟫_ℝ := by
    rw [inner_neg_right,real_inner_comm]
  simp_rw [he,integral_neg]
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    have h0 : Y x = 0 := notMem_support.mp (fun h ↦ hx (hYS (subset_tsupport _ h)))
    rw [h0,inner_zero_right])).symm

end LeanGeometry.Ilmanen1995
