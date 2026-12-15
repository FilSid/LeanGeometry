module

public import LeanGeometry.Ilmanen1995.MarkedProjectedGraph
public import LeanGeometry.Ilmanen1995.WeakStaticShrinkerLimit
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # The weak vector equation on projected charts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E} {m : ℝ}

private theorem integral_of_marked_chart [IsLocallyFiniteMeasure W]
    (hg : HasSurfaceTangentGraph W A θ τ)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass W).support U p V G)
    (hm : ∀ a ∈ V, θ (G a) = m)
    (hm0 : 0 < m) {f : SurfaceVarifoldPoint E → ℝ} {g : Plane → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : ∀ q, q.1 ∉ U → f q = 0) (he : ∀ a : V, f (h.marked a) = g a) :
    Integrable g (volume.withDensity (coareaAreaDensity G V)) ∧
    (∫ q, f q ∂W) = m * ∫ a, g a ∂(volume.withDensity (coareaAreaDensity G V)) := by
  let ν := volume.withDensity (coareaAreaDensity G V)
  let ι := (Subtype.val : V → Plane)
  have hi : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe h.2.1.measurableSet
  have heq : (ν.comap ι).map ι = ν := by
    rw [hi.map_comap, Subtype.range_coe_subtype]
    simp only [ofPred_mem_eq]
    unfold ν coareaAreaDensity
    rw [withDensity_indicator h.2.1.measurableSet,restrict_withDensity h.2.1.measurableSet,
      Measure.restrict_restrict h.2.1.measurableSet,inter_self]
  have hf' : Integrable f (W.restrict (Prod.fst ⁻¹' U)) :=
    (hf.integrable_of_hasCompactSupport hc).restrict
  rw [hg.restrict_marked_chart h hm,integrable_smul_measure (ENNReal.ofReal_pos.mpr hm0).ne'
    ENNReal.ofReal_ne_top,integrable_map_measure hf.aestronglyMeasurable
      h.continuous_marked.measurable.aemeasurable] at hf'
  constructor
  · change Integrable g ν
    rw [← heq,hi.integrable_map_iff]
    exact hf'.congr (Eventually.of_forall he)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Prod.fst ⁻¹' U) hs, hg.restrict_marked_chart h hm,integral_smul_measure,
      ENNReal.toReal_ofReal hm0.le,smul_eq_mul,integral_map
        h.continuous_marked.measurable.aemeasurable hf.aestronglyMeasurable]
    congr 1
    exact (integral_congr_ae (μ := ν.comap ι) (f := f ∘ h.marked) (g := g ∘ ι)
      (Eventually.of_forall he)).trans ((hi.integral_map g).symm.trans
        (congrArg (fun ρ ↦ ∫ a, g a ∂ρ) heq))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem IsProjectedSurfaceChart.lift_test
    (h : IsProjectedSurfaceChart A U p V G)
    {Z : Plane → E} (hZ : ContDiff ℝ 1 Z) (hc : HasCompactSupport Z)
    (hs : tsupport Z ⊆ V) :
    ∃ Y : E → E, ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧ tsupport Y ⊆ U ∧
      EqOn (Y ∘ G) Z V := by
  have hK := hc.image_of_continuousOn (h.2.2.2.2.continuousOn.mono hs)
  have hKU : G '' tsupport Z ⊆ U := by
    rintro _ ⟨a,ha,rfl⟩
    exact (h.regular.2.2 a (hs ha)).1.2
  obtain ⟨B,hB,hKB,hBU,hcB⟩ := exists_open_between_and_isCompact_closure hK h.1 hKU
  obtain ⟨χ,hχ,_,hχs,hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hB hK.isClosed hKB
  let Y (x : E) := χ x • Z (p x)
  have hy : tsupport Y ⊆ closure B :=
    (tsupport_smul_subset_left χ (Z ∘ p)).trans (by rw [tsupport,hχs])
  refine ⟨Y,hχ.smul (hZ.comp p.contDiff),hcB.of_isClosed_subset (isClosed_tsupport _) hy,
    hy.trans hBU,?_⟩
  intro a ha
  change χ (G a) • Z (p (G a)) = Z a
  rw [h.2.2.2.1 _ ha]
  by_cases hz : Z a = 0
  · rw [hz,smul_zero]
  rw [(hχ1 _).mp (mem_image_of_mem _ (subset_tsupport Z hz)),one_smul]

/-- The weak vector equation on the parameter domain, with the actual
induced area, for every compactly supported chart field. Integrability
is part of the assertion on both sides. -/
@[expose] public def IsWeakShrinkerChartOn (V : Set Plane) (G : Plane → E) : Prop :=
  let ν := volume.withDensity (coareaAreaDensity G V)
  ∀ Z : Plane → E, ContDiff ℝ 1 Z → HasCompactSupport Z → tsupport Z ⊆ V →
    Integrable (chartTangentDivergence G frame Z) ν ∧
    Integrable (fun z ↦ ⟪chartNormalPosition G frame 0 z,Z z⟫_ℝ) ν ∧
    (∫ z, chartTangentDivergence G frame Z z ∂ν) =
      (1/2 : ℝ) * ∫ z, ⟪chartNormalPosition G frame 0 z,Z z⟫_ℝ ∂ν

/-- Pull the weak ambient shrinker identity back to the whole graph,
using the projection to extend arbitrary chart variations and cancelling
the positive multiplicity common to the two marked integrals. -/
public theorem IsWeakStaticSurfaceShrinker.weak_shrinker_chart [IsLocallyFiniteMeasure W]
    (hw : IsWeakStaticSurfaceShrinker W)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass W).support U p V G)
    (hm : ∀ a ∈ V, θ (G a) = m) (hm0 : 0 < m) :
    IsWeakShrinkerChartOn V G := by
  intro Z hZ hc hs
  obtain ⟨Y,hY,hYc,hYs,he⟩ := h.lift_test hZ hc hs
  obtain ⟨hdiv,hD⟩ := integral_of_marked_chart hg h hm hm0
    (g := chartTangentDivergence G frame Z)
    (continuous_surfaceVarifoldDivergence hY)
    (hasCompactSupport_surfaceVarifoldDivergence hYc)
    (fun q hq ↦ surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport (fun ht ↦ hq (hYs ht)))
    (by
      intro a
      exact (surfaceVarifoldDivergence_chartSurfacePlane_eq_chart
        (h.2.2.2.2.contDiffAt (h.2.1.mem_nhds a.property)).differentiableAt_one
        hY.contDiffAt.differentiableAt_one (h.regular.2.2 _ a.property).2.2.2).trans (by
          unfold chartTangentDivergence
          rw [(he.eventuallyEq_of_mem (h.2.1.mem_nhds a.property)).fderiv_eq]))
  obtain ⟨hpos,hP⟩ := integral_of_marked_chart hg h hm hm0
    (g := fun z ↦ ⟪chartNormalPosition G frame 0 z,Z z⟫_ℝ)
    (continuous_surfaceVarifoldDriftTest hY.continuous)
    (hasCompactSupport_surfaceVarifoldDriftTest hYc)
    (by
      intro q hq
      have hz : Y q.1 = 0 := notMem_support.mp (fun ht ↦ hq (hYs (subset_tsupport Y ht)))
      rw [surfaceVarifoldDriftTest,hz,inner_zero_right])
    (by
      intro a
      unfold chartNormalPosition
      rw [sub_zero, Submodule.starProjection_orthogonal_val, ← he a.property]
      rfl)
  refine ⟨hdiv,hpos,mul_left_cancel₀ hm0.ne' ?_⟩
  rw [← hD,mul_left_comm,← hP]
  exact hw Y hY hYc

end LeanGeometry.Ilmanen1995
