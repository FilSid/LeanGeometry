module

public import LeanGeometry.Ilmanen1995.PlaneGraphArea
public import LeanGeometry.Ilmanen1995.PlaneGraphDensity
public import LeanGeometry.Ilmanen1995.SheetGraphRadialExcess
import all LeanGeometry.Ilmanen1995.SheetGraphRadialExcess
import Mathlib.Tactic.Linarith

/-! # Directional defects on a marked sheet of arbitrary codimension

The projected Hausdorff mass dominates base area. The tangent mark on
the patch is determined by containment and the strong tangent of the
original varifold, even where a different sheet touches the patch.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Metric Huisken1990
open scoped InnerProductSpace ContDiff ENNReal

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s η : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

public theorem HasLocalUnitSheets.plane_defect_le
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    {e : Fin 2 → E} {F : P → E} {U : Set P} {z : P} {L : ℝ}
    (hU : IsOpen U) (hF : IsPlaneShrinkerGraphOn e F U)
    (hi : F '' U ⊆ (surfaceVarifoldMass (V j)).support)
    (hB : closedBall z L ⊆ U) (hb : F '' closedBall z L ⊆ ball p s)
    (hs : ∀ x ∈ closedBall z L, ‖D F x - planeLift e‖ ≤ quantitativeCGrad)
    (n : E) (hn : ‖n‖ = 1) :
    (∫ x in closedBall z L, PrescribedMode.defect ((innerSL ℝ n) ∘ F) z x ^ 2) ≤
      4 * ∫ q in Prod.fst ⁻¹' (F '' closedBall z L),
        ‖(q.1 - F z) - q.2.val (q.1 - F z)‖ ^ 2 ∂(V j) := by
  by_cases hL : 0 ≤ L
  case neg => simp [closedBall_eq_empty.mpr (lt_of_not_ge hL)]
  let _ := hc.2.1.1 j
  let B := closedBall z L
  let S := F '' B
  let Z := (V j).restrict (Prod.fst ⁻¹' S)
  let π₀ := fun q : SurfaceVarifoldPoint E ↦ planeCoords e q.1
  let u := (innerSL ℝ n) ∘ F
  let g := fun x ↦ PrescribedMode.defect u z x ^ 2
  let f := fun q : SurfaceVarifoldPoint E ↦ ‖(q.1 - F z) - q.2.val (q.1 - F z)‖ ^ 2
  have hcomp : IsCompact S := (isCompact_closedBall z L).image_of_continuousOn
    (hF.2.1.continuousOn.mono hB)
  have hS := hcomp.measurableSet
  have hm : Measurable π₀ := (planeCoords e).continuous.measurable.comp measurable_fst
  have hmap : Z.map π₀ = (volume.withDensity (coareaAreaDensity F U)).restrict B := by
    have hS' : S ⊆ (surfaceVarifoldMass (V j)).support ∩ ball p s :=
      subset_inter ((image_mono hB).trans hi) hb
    have he : Z.map Prod.fst = (μHE[2] : Measure E).restrict S := by
      unfold Z
      rw [← Measure.restrict_map measurable_fst hS]
      change (surfaceVarifoldMass (V j)).restrict S = _
      rw [← Measure.restrict_restrict_of_subset hb, hc.area hg j,
        Measure.restrict_restrict_of_subset hS']
    rw [show π₀ = (planeCoords e) ∘ Prod.fst from rfl, ← Measure.map_map
      (planeCoords e).continuous.measurable measurable_fst, he]
    exact hF.map_restrict_graph_area hU hB measurableSet_closedBall
  have hdom : (volume : Measure P).restrict B ≤ Z.map π₀ := by
    rw [hmap, restrict_withDensity measurableSet_closedBall]
    conv_lhs => rw [← withDensity_one (μ := (volume : Measure P).restrict B)]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [Pi.one_apply, coareaAreaDensity, indicator_of_mem (hB hx)]
    exact ENNReal.one_le_ofReal.mpr (hF.one_le_surfaceDensity hU (hB hx))
  have hu : ContDiffOn ℝ 1 u U :=
    (innerSL ℝ n).contDiff.comp_contDiffOn (hF.2.1.of_le (by norm_num))
  have hg' : ContinuousOn g U :=
    (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_id.sub continuousOn_const)).sub
        (hu.continuousOn.sub continuousOn_const)).pow 2
  have hgm : AEStronglyMeasurable g (Z.map π₀) := by
    rw [hmap]
    exact (hg'.mono hB).aestronglyMeasurable measurableSet_closedBall
  have hf : Integrable f Z := by
    have hcont : Continuous f :=
      (continuous_surfaceVarifoldNormalPosition.comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm.pow 2
    exact hcont.continuousOn.integrableOn_compact (isProperMap_fst_of_compactSpace.isCompact_preimage hcomp)
  have hle : (g ∘ π₀) ≤ᵐ[Z] fun q ↦ 4 * f q := by
    filter_upwards [ae_restrict_mem (measurable_fst hS),
      ae_restrict_of_ae (ae_tangent_of_submeasure hg (hc.2.1.le j))] with q hq ht
    rcases q with ⟨y, Q⟩
    change y ∈ S at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have ht' := HasStrongSurfaceTangent.mono ht (hi.trans (hc.2.1.support_subset j))
    have hQ := ((hF.projectedChart hU).unique_strong_tangent (hB hx) Q).mp ht'
    change g (planeCoords e (F x)) ≤ 4 * ‖(F x - F z) - Q.val (F x - F z)‖ ^ 2
    rw [hF.2.2.1 x (hB hx), hQ]
    have h := hF.defect_le hU (hB (mem_closedBall_self hL)) (hB hx) (hs x hx) n hn
    rw [chartNormalPosition, Submodule.starProjection_orthogonal_val] at h
    exact h
  have hgi : Integrable g (Z.map π₀) := by
    rw [integrable_map_measure hgm hm.aemeasurable]
    exact (hf.const_mul 4).mono' (hgm.comp_aemeasurable hm.aemeasurable)
      (hle.mono fun q hq ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (g ∘ π₀) q from sq_nonneg _)])
  refine (integral_mono_measure hdom (Eventually.of_forall fun _ ↦ sq_nonneg _) hgi).trans ?_
  rw [integral_map hm.aemeasurable hgm, ← integral_const_mul]
  exact integral_mono_ae ((integrable_map_measure hgm hm.aemeasurable).mp hgi) (hf.const_mul 4) hle

end LeanGeometry.Ilmanen1995
