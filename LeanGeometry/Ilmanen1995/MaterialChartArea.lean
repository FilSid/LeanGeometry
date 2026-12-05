module

public import LeanGeometry.Ilmanen1995.ChartArea
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Overlap compatibility of material area

Area in each material chart is the pushforward of its Gram density.
Changing coordinates on the overlap identifies the two local measures.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem map_withDensity_coareaAreaDensity_transition
    (e : OpenPartialHomeomorph Plane Plane) (he : ContDiffOn ℝ 1 e e.source)
    {p q : Plane → M} (hp : Measurable p) (hq : Measurable q)
    (hChart : EqOn p (q ∘ e) e.source)
    (F₁ F₂ : Plane → E) (hF : ContDiffOn ℝ 1 F₂ e.target)
    (hComp : EqOn F₁ (F₂ ∘ e) e.source) :
    (volume.withDensity (coareaAreaDensity F₁ e.source)).map p =
      (volume.withDensity (coareaAreaDensity F₂ e.target)).map q := by
  have : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hFrame : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
    funext i
    fin_cases i <;> simp
  ext B hB
  rw [Measure.map_apply hp hB, Measure.map_apply hq hB, coareaAreaDensity, coareaAreaDensity,
    withDensity_indicator e.open_source.measurableSet, withDensity_indicator e.open_target.measurableSet,
    withDensity_apply _ (hp hB), withDensity_apply _ (hq hB), Measure.restrict_restrict (hp hB),
    Measure.restrict_restrict (hq hB)]
  let S := p ⁻¹' B ∩ e.source
  have hS : MeasurableSet S := (hp hB).inter e.open_source.measurableSet
  have hEqImg : e '' S = q ⁻¹' B ∩ e.target := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzB, hz⟩, rfl⟩
      refine ⟨?_, e.map_source hz⟩
      change (q ∘ e) z ∈ B
      rwa [← hChart hz]
    · rintro ⟨hyB, hy⟩
      have hz := e.map_target hy
      refine ⟨e.symm y, ⟨?_, hz⟩, e.right_inv hy⟩
      change p (e.symm y) ∈ B
      rw [hChart hz]
      rwa [Function.comp_apply, e.right_inv hy]
  have heD (z : Plane) (hz : z ∈ e.source) : DifferentiableAt ℝ e z :=
    (he.differentiableOn one_ne_zero).differentiableAt (e.open_source.mem_nhds hz)
  rw [← hEqImg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun z hz ↦ (heD z hz.2).hasFDerivAt.hasFDerivWithinAt) (e.injOn.mono inter_subset_right)]
  apply setLIntegral_congr_fun hS
  intro z hz
  have hAgree : F₁ =ᶠ[𝓝 z] F₂ ∘ e :=
    (e.open_source.eventually_mem hz.2).mono fun _ hy ↦ hComp hy
  have hFz : DifferentiableAt ℝ F₂ (e z) :=
    (hF.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds (e.map_source hz.2))
  have hDensity : Huisken1990.surfaceDensity F₁ frame z =
      |(fderiv ℝ e z).toLinearMap.det| * Huisken1990.surfaceDensity F₂ frame (e z) := by
    rw [hFrame]
    have hD := hAgree.fderiv_eq (𝕜 := ℝ)
    exact (congrArg (fun L : Plane →L[ℝ] E ↦ Real.sqrt
      (Matrix.gram ℝ (fun i ↦ L (Module.Basis.finTwoProd ℝ i))).det) hD).trans
        (Huisken1990.surfaceDensity_comp_basis (Module.Basis.finTwoProd ℝ) (heD z hz.2) hFz)
  dsimp only
  rw [hDensity, ENNReal.ofReal_mul (abs_nonneg _)]

private theorem restrict_map_coareaAreaDensity (p : Plane → M) (hp : Measurable p)
    (F : Plane → E) {V : Set Plane} (hV : MeasurableSet V) {O : Set M} (hO : MeasurableSet O) :
    ((volume.withDensity (coareaAreaDensity F V)).map p).restrict O =
      (volume.withDensity (coareaAreaDensity F (V ∩ p ⁻¹' O))).map p := by
  rw [Measure.restrict_map hp hO, coareaAreaDensity, coareaAreaDensity,
    withDensity_indicator hV, withDensity_indicator (hV.inter (hp hO)),
    restrict_withDensity (hp hO), Measure.restrict_restrict (hp hO), inter_comm V]

/-- Induced area measure is independent of the choice between two smooth
material charts on their overlap. Coordinate maps are needed only on their
open targets; measurable total extensions suffice in the pushforward. -/
public theorem restrict_area_eq_of_material_chart_overlap
    [TopologicalSpace M] [OpensMeasurableSpace M]
    (e₁ e₂ : OpenPartialHomeomorph M Plane)
    (he : ContDiffOn ℝ 1 (e₁.symm.trans e₂) (e₁.symm.trans e₂).source)
    {p₁ p₂ : Plane → M} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hInv₁ : EqOn p₁ e₁.symm e₁.target) (hInv₂ : EqOn p₂ e₂.symm e₂.target)
    (F : M → E) (hF₂ : ContDiffOn ℝ 1 (F ∘ p₂) e₂.target) :
    ((volume.withDensity (coareaAreaDensity (F ∘ p₁) e₁.target)).map p₁).restrict
        (e₁.source ∩ e₂.source) =
      ((volume.withDensity (coareaAreaDensity (F ∘ p₂) e₂.target)).map p₂).restrict
        (e₁.source ∩ e₂.source) := by
  let O := e₁.source ∩ e₂.source
  have hO : MeasurableSet O := (e₁.open_source.inter e₂.open_source).measurableSet
  rw [restrict_map_coareaAreaDensity p₁ hp₁ _ e₁.open_target.measurableSet hO,
    restrict_map_coareaAreaDensity p₂ hp₂ _ e₂.open_target.measurableSet hO]
  let e := e₁.symm.trans e₂
  have hSrc : e₁.target ∩ p₁ ⁻¹' O = e.source := by
    change _ = (e₁.symm.trans e₂).source
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    ext z
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      change e₁.symm z ∈ e₂.source
      rw [← hInv₁ hz]
      exact h.2
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      change p₁ z ∈ O
      rw [hInv₁ hz]
      exact ⟨e₁.map_target hz, h⟩
  have hTgt : e₂.target ∩ p₂ ⁻¹' O = e.target := by
    change _ = (e₁.symm.trans e₂).target
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target]
    ext z
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      change e₂.symm z ∈ e₁.source
      rw [← hInv₂ hz]
      exact h.1
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      change p₂ z ∈ O
      rw [hInv₂ hz]
      exact ⟨h, e₂.map_target hz⟩
  rw [hSrc, hTgt]
  have hS : e.source = e₁.target ∩ e₁.symm ⁻¹' e₂.source := e₁.symm.trans_source e₂
  have hT : e.target = e₂.target ∩ e₂.symm ⁻¹' e₁.source := e₁.symm.trans_target e₂
  have hParam : EqOn p₁ (p₂ ∘ e) e.source := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hS ▸ hz
    calc
      p₁ z = e₁.symm z := hInv₁ hz₁
      _ = e₂.symm (e₂ (e₁.symm z)) := (e₂.left_inv hz₂).symm
      _ = p₂ (e z) := (hInv₂ (e₂.map_source hz₂)).symm
  exact map_withDensity_coareaAreaDensity_transition e he hp₁ hp₂ hParam
    (F ∘ p₁) (F ∘ p₂) (hF₂.mono fun _ hz ↦ (hT ▸ hz).1)
    (fun _ hz ↦ congrArg F (hParam hz))

end LeanGeometry.Ilmanen1995
