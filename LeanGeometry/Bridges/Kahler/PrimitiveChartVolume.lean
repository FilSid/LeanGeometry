module

public import LeanGeometry.Bridges.Kahler.ChartNull
public import LeanGeometry.Geometry.Kahler.PrimitiveChartTransfer
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction

/-! # Null sets of the metric and Euclidean chart volumes

Inside each preferred chart, compact exhaustion identifies the local
measure with the original metric volume. Cancelling the positive chart
density and using smooth transitions transfers arbitrary almost
everywhere assertions between the manifold and all atlas domains.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Eu" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem ae_haar_iff [m₁ : MeasurableSpace Eu] [h₁ : BorelSpace Eu]
    (μ₁ : Measure Eu) [μ₁.IsAddHaarMeasure]
    (D : Set Eu) (P : Eu → Prop) :
    (∀ᵐ y ∂μ₁.restrict D, P y) ↔
      (letI : MeasurableSpace Eu := borel Eu
       ∀ᵐ y ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := Eu)).restrict D,
         P y) := by
  have hm : m₁ = borel Eu := h₁.measurable_eq
  subst m₁
  let : MeasurableSpace Eu := borel Eu
  let : BorelSpace Eu := ⟨rfl⟩
  let μ₂ : Measure Eu := DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := Eu)
  exact ⟨fun h ↦ h.filter_mono ((Measure.absolutelyContinuous_isAddHaarMeasure μ₂ μ₁).restrict D).ae_le,
    fun h ↦ h.filter_mono ((Measure.absolutelyContinuous_isAddHaarMeasure μ₁ μ₂).restrict D).ae_le⟩

private theorem ae_local_iff (hw : IsPositiveForm w) (α : X) (P : X → Prop) :
    (∀ᵐ x ∂μ(w,hw).restrict (chartAt V α).source, P x) ↔
      ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain (achart V α) ⊤),
        P ((euclideanChart (achart V α)).symm y) := by
  let g := realMetricOfPositive w hw
  let a := euclideanChart (achart V α)
  let ν := DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure g α
  have hν : (∀ᵐ x ∂μ(w,hw).restrict (chartAt V α).source, P x) ↔ ∀ᵐ x ∂ν, P x := by
    let S := (chartAt V α).source
    have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V X
    have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace V X
    have : LocallyCompactSpace S := (chartAt V α).open_source.locallyCompactSpace
    let K := fun j ↦ Subtype.val '' compactCovering S j
    have hK : ⋃ j, K j = S := by
      simp only [K,← image_iUnion,iUnion_compactCovering,image_univ,Subtype.range_coe]
    have hs : ∀ᵐ x ∂ν, x ∈ S := by
      have h := chartLocalMeasure_apply_of_disjoint_source g α
        (chartAt V α).open_source.measurableSet.compl (show Disjoint Sᶜ S from disjoint_compl_left)
      simpa only [mem_compl_iff,not_not] using measure_eq_zero_iff_ae_notMem.mp h
    change (∀ᵐ x ∂μ(w,hw).restrict S, P x) ↔ _
    rw [← Measure.restrict_eq_self_of_ae_mem hs,← hK,ae_restrict_iUnion_iff,ae_restrict_iUnion_iff]
    refine forall_congr' fun j ↦ ?_
    have hk : IsCompact (K j) := (isCompact_compactCovering S j).image continuous_subtype_val
    rw [DifferentialGeometry.Analysis.Integration.Measure.riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict
      g α hk (by rintro _ ⟨x,_,rfl⟩; exact x.property)]
  rw [hν]
  let D := (extChartAt J α).target
  have he := ae_haar_iff MeasureTheory.volume D (fun y ↦ P (a.symm y))
  let : MeasurableSpace Eu := borel Eu
  let : BorelSpace Eu := ⟨rfl⟩
  let τ : Measure Eu := DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := Eu)
  have hD : D = a.target := by
    unfold D
    rw [extChartAt_target,ModelWithCorners.range_eq_univ,inter_univ]
    rfl
  have hD' : (potentialDomain (achart V α) ⊤ : Set Eu) = D := by
    rw [hD]
    exact inter_eq_left.mpr fun _ _ ↦ mem_univ _
  rw [hD']
  refine Iff.trans ?_ he.symm
  let f := fun y : Eu ↦ ENNReal.ofReal
    (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartDensity g α (a.symm y))
  have hmem : ∀ᵐ y ∂τ.restrict D, y ∈ a.target := by
    rw [← hD]
    exact ae_restrict_mem (measurableSet_extChartAt_target (I := J) α)
  have hac := withDensity_absolutelyContinuous (τ.restrict D) f
  have hsymm : AEMeasurable a.symm ((τ.restrict D).withDensity f) :=
    (aemeasurable_extChartAt_symm_restrict_target (I := J) α).mono_ac hac
  have hf : AEMeasurable f (τ.restrict D) := aemeasurable_chartDensity_symm_pullback g α
  have hpos : ∀ᵐ y ∂τ.restrict D, f y ≠ 0 := by
    filter_upwards [hmem] with y hy
    apply (ENNReal.ofReal_pos.mpr _).ne'
    apply DifferentialGeometry.Analysis.Integration.Measure.Chart.chartDensity_pos
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact a.map_target hy
  change (∀ᵐ x ∂((τ.restrict D).withDensity f).map a.symm, P x) ↔ _
  rw [ae_map_symm_iff_of_mem_target a _ (hmem.filter_mono hac.ae_le) hsymm P,ae_withDensity_iff' hf]
  exact ⟨fun h ↦ (h.and hpos).mono fun _ h' ↦ h'.1 h'.2,fun h ↦ h.mono fun _ hx _ ↦ hx⟩

/-- Almost everywhere for the metric volume is equivalent to almost
everywhere in every chart. No measurability of the predicate is required. -/
theorem ae_volume_iff_potentialDomain (hw : IsPositiveForm w) (P : X → Prop) :
    (∀ᵐ x ∂μ(w,hw), P x) ↔ ∀ e : Chart n X, ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      P ((euclideanChart e).symm y) := by
  obtain ⟨s,hc,hs⟩ : ∃ s : Set X, s.Countable ∧ ⋃ x ∈ s, (chartAt V x).source = univ :=
    countable_cover_nhds_of_sigmaCompact fun x : X ↦ chart_source_mem_nhds V x
  constructor
  · intro h
    have : Countable s := hc.to_subtype
    refine ae_potentialDomain_of_cover ⊤ (fun i : s ↦ achart V i.val) ?_
      (fun i ↦ (hw.ae_local_iff i.val P).mp (ae_restrict_of_ae h))
    change univ ⊆ ⋃ i : s, (chartAt V i.val).source
    simpa only [iUnion_subtype] using hs.ge
  · intro h
    rw [← Measure.restrict_univ (μ := μ(w,hw)),← hs,ae_restrict_biUnion_iff _ hc]
    exact fun i _ ↦ (hw.ae_local_iff i P).mpr (h _)

end LeanGeometry.Kahler.IsPositiveForm
