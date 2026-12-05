module

public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
public import LeanGeometry.Ilmanen1995.NormalizedRadialCoarea

/-! # Scalar coarea on an actual proper material slice -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- Scalar coarea with the given slice's Gram area, native induced gradient and
arclength on regular levels. The level measures live on the material, so
distinct sheets over the same ambient points retain their multiplicity. -/
public theorem ProperImmersedSurfaceSlice.exists_scalar_coarea
    (S : ProperImmersedSurfaceSlice M E) (f : M → ℝ) (hf : Measurable f)
    (hfC : ∀ i, ContDiffOn ℝ 2 (f ∘ S.inverse i) (S.charts i).target) :
    let R := {x : M | ∃ i, x ∈ (S.charts i).source ∧
      fderiv ℝ (f ∘ S.inverse i) (S.charts i x) ≠ 0}
    ∃ (G : M → E) (e : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M)
      (levelMeasure : ℝ → Measure M),
      Continuous G ∧
      (∀ i z, z ∈ (S.charts i).target → G (S.inverse i z) =
        Huisken1990.chartGradient (S.position ∘ S.inverse i) frame (f ∘ S.inverse i) z) ∧
      (⋃ i, (e i).source) = R ∧
      (∀ i, Measurable (q i) ∧ EqOn (q i) (e i).symm (e i).target ∧
        EqOn (Prod.fst ∘ e i) f (e i).source) ∧
      (∀ i, ContDiffOn ℝ 1 (S.position ∘ q i) (e i).target) ∧
      (∀ i j, ContDiffOn ℝ 1 ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source) ∧
      (∀ i z, z ∈ (e i).target →
        LinearIndependent ℝ (fun l : Fin 2 ↦ fderiv ℝ (S.position ∘ q i) z (frame l))) ∧
      (∀ i u, (levelMeasure u).restrict (e i).source =
        (volume.withDensity (fun s ↦ coareaSliceDensity (S.position ∘ q i) (e i).target (u, s))).map
          (fun s ↦ q i (u, s))) ∧
      (∀ u, (levelMeasure u).restrict (R ∩ f ⁻¹' {u}) = levelMeasure u) ∧
      (∀ᵐ u : ℝ ∂volume, f ⁻¹' {u} ⊆ R) ∧
      ∀ w : M → ℝ≥0∞, Measurable w →
        Measurable (fun u ↦ ∫⁻ x, w x ∂levelMeasure u) ∧
        (∫⁻ x, w x * ENNReal.ofReal ‖G x‖ ∂S.area) =
          ∫⁻ u : ℝ, ∫⁻ x, w x ∂levelMeasure u := by
  have hCover : (⋃ i, (S.charts i).source) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (S.cover x)
  have hTransition (i j : ℕ) :
      ContDiffOn ℝ 1 ((S.charts i).symm.trans (S.charts j))
        ((S.charts i).symm.trans (S.charts j)).source :=
    (S.transitions i j).of_le (by norm_num)
  have hImm (i : ℕ) (z : Plane) (hz : z ∈ (S.charts i).target) :
      Injective (fderiv ℝ (S.position ∘ S.inverse i) z) := by
    have hb : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
      funext j
      fin_cases j <;> simp
    exact LinearMap.injective_of_linearIndependent
      (f := (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap)
      (by rw [hb, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent i z hz)
  obtain ⟨G, hG, hGChart⟩ := exists_continuous_material_gradient S.charts hCover hTransition
    S.inverse S.inverse_eq S.position S.smooth hImm f (fun i ↦ (hfC i).of_le (by norm_num))
  let g : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ‖G x‖
  let ar (i : ℕ) :=
    (volume.withDensity (coareaAreaDensity (S.position ∘ S.inverse i) (S.charts i).target)).map
      (S.inverse i)
  let μ := Measure.sum fun i ↦ (ar i).restrict (disjointed (fun i ↦ (S.charts i).source) i)
  obtain ⟨hArea, e, q, levelMeasure, hCoverR, hCharts, hSmooth, hTransitions, _, _, hRank, _,
    hArc, hSupport, hRegular, hCoarea⟩ :=
    exists_lintegral_coarea_material_atlas_with_smooth_product S.charts hCover hTransition S.inverse S.inverseMeasurable
      S.inverse_eq S.position (fun i ↦ (S.smooth i).of_le (by norm_num)) hImm f hf hfC g
      hG.norm.measurable.ennreal_ofReal
      (fun i z hz ↦ congrArg (fun v : E ↦ ENNReal.ofReal ‖v‖) (hGChart i z hz))
  have hμ : μ = S.area := by
    apply measure_eq_of_restrict_countable_cover_eq (fun i ↦ (S.charts i).source)
      (fun i ↦ (S.charts i).open_source.measurableSet)
    · rw [hCover, Measure.restrict_univ]
    · rw [hCover, Measure.restrict_univ]
    · intro i
      exact (hArea i).trans (S.area_chart i).symm
  refine ⟨G, e, q, levelMeasure, hG, hGChart, hCoverR, hCharts, hSmooth, hTransitions, hRank,
    hArc, hSupport, hRegular, ?_⟩
  simpa only [g, ← hμ] using hCoarea

end LeanGeometry.Ilmanen1995
