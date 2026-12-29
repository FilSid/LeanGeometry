module

public import LeanGeometry.Geometry.Kahler.PrimitiveOpenForm
public import LeanGeometry.Bridges.Kahler.PositiveVolumeChart
import LeanGeometry.Bridges.Kahler.FiberVarianceOpenMetric

/-! # Riemannian volume on an open Kähler submanifold

The Euclidean chart factors cancel between the original metric and its
restriction. The result compares actual measures on the original space.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Pushing the volume of the restricted form along the inclusion gives
the restriction of the original Riemannian volume. -/
theorem IsPositiveForm.map_volume_restrictClosed (hw : IsPositiveForm w)
    (U : Opens X) [hU : Nonempty U] [SigmaCompactSpace U] :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace U := borel U
    μ(U,restrictClosed w U,positive_restrictClosed hw U).map (Subtype.val : U → X) =
      μ(X,w,hw).restrict (U : Set X) := by
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let hW := positive_restrictClosed hw U
  let m := hW.measureOfVolume hW.volume
  let M := hw.measureOfVolume hw.volume
  let ι := (Subtype.val : U → X)
  have hι : Measurable ι := continuous_subtype_val.measurable
  have : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact V U
  obtain ⟨c,_,hc⟩ := exists_measureOfVolume_chart n
  have hloc (x : U) : (m.map ι).restrict (chartAt V x.val).source =
      (M.restrict (U : Set X)).restrict (chartAt V x.val).source := by
    let e := achart V x
    let j := achart V x.val
    let A := euclideanChart e
    let B := euclideanChart j
    let v := fun y : E ↦ ENNReal.ofReal (c * hW.volume.density e ((euclideanModelEquiv n).symm y))
    let V₀ := fun y : E ↦ ENNReal.ofReal (c * hw.volume.density j ((euclideanModelEquiv n).symm y))
    let ν := (MeasureTheory.volume.restrict A.target).withDensity v
    let ν₀ := (MeasureTheory.volume.restrict B.target).withDensity V₀
    have hf : AEMeasurable A.symm ν :=
      (A.symm.continuousOn.aemeasurable A.open_target.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hf₀ : AEMeasurable B.symm ν₀ :=
      (B.symm.continuousOn.aemeasurable B.open_target.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hA : ι ⁻¹' (chartAt V x.val).source = A.source :=
      (j.val.subtypeRestr_source hU).symm
    have hB : (B.symm ⁻¹' (U : Set X)) ∩ B.target = A.target := by
      ext y
      rw [mem_inter_iff,and_comm]
      let z := (euclideanModelEquiv n).symm y
      change z ∈ j.val.target ∧ j.val.symm z ∈ (U : Set X) ↔
        z ∈ j.val.target ∧ j.val.symm z ∈ (U.openPartialHomeomorphSubtypeCoe hU).target
      rw [U.openPartialHomeomorphSubtypeCoe_target]
    have hν : ν₀.restrict (B.symm ⁻¹' (U : Set X)) = ν := by
      unfold ν₀ ν
      rw [restrict_withDensity',Measure.restrict_restrict' B.open_target.measurableSet,hB]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem A.open_target.measurableSet] with y hy
      unfold V₀ v
      rw [hw.volume_restrictClosed_density U e j rfl (show
        (euclideanModelEquiv n).symm y ∈ e.val.target from hy)]
    rw [Measure.restrict_map hι (chartAt V x.val).open_source.measurableSet,hA,
      Measure.restrict_comm (chartAt V x.val).open_source.measurableSet]
    change (m.restrict A.source).map ι = (M.restrict B.source).restrict (U : Set X)
    rw [show m.restrict A.source = ν.map A.symm from hc hW hW.volume x,
      show M.restrict B.source = ν₀.map B.symm from hc hw hw.volume x.val,
      hι.aemeasurable.map_map_of_aemeasurable hf,
      Measure.restrict_map_of_aemeasurable hf₀ U.isOpen.measurableSet,hν]
    apply Measure.map_congr
    have hmem : ∀ᵐ y ∂ν, y ∈ A.target :=
      (ae_restrict_mem A.open_target.measurableSet).filter_mono
        (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hmem] with y hy
    exact j.val.subtypeRestr_symm_apply hU hy
  obtain ⟨s,hs,hcov⟩ : ∃ s : Set U, s.Countable ∧ ⋃ x ∈ s, (chartAt V x).source = univ :=
    countable_cover_nhds_of_sigmaCompact fun x : U ↦ chart_source_mem_nhds V x
  have : Countable s := hs.to_subtype
  let D := ⋃ x : s, (chartAt V x.val.val).source
  have hsub : (U : Set X) ⊆ D := by
    intro x hx
    have h : (⟨x,hx⟩ : U) ∈ ⋃ y ∈ s, (chartAt V y).source := hcov.symm ▸ mem_univ _
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp h
    apply mem_iUnion.mpr
    exact ⟨⟨y,hy⟩,show (⟨x,hx⟩ : U) ∈ ι ⁻¹' (chartAt V y.val).source by
      rwa [← (chartAt V y.val).subtypeRestr_source hU]⟩
  have h := Measure.restrict_iUnion_congr.mpr (fun x : s ↦ hloc x.val)
  have hm : ∀ᵐ x ∂m.map ι, x ∈ D :=
    ae_map_iff hι.aemeasurable (isOpen_iUnion (fun x : s ↦
      (chartAt V x.val.val).open_source)).measurableSet |>.mpr
      (ae_of_all _ fun x ↦ hsub x.property)
  have hM : ∀ᵐ x ∂M.restrict (U : Set X), x ∈ D :=
    (ae_restrict_mem U.isOpen.measurableSet).mono fun _ hx ↦ hsub hx
  rw [Measure.restrict_eq_self_of_ae_mem hm,Measure.restrict_eq_self_of_ae_mem hM] at h
  simpa only [m,M,hW,ι,IsPositiveForm.measureOfVolume_volume] using h


/-- In a base chart, the restriction of a weighted projected measure
is recovered by mapping its coordinate representative back to the base.
No invariance of the open set is required. -/
theorem IsPositiveForm.map_volume_on_base_chart (hw : IsPositiveForm w)
    {d : ℕ} {Y : Type*} [TopologicalSpace Y] {π : X → Y} (hπ : Continuous π)
    (g : OpenPartialHomeomorph Y (Fin d → ℂ)) (B : Opens (EuclideanSpace ℂ (Fin d)))
    (U : Opens X) [Nonempty U] [SigmaCompactSpace U]
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv d (g (π x)) ∈ B)
    (ρ : X → ℝ≥0∞) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace U := borel U
    letI : MeasurableSpace Y := borel Y
    let D := g.source ∩ g ⁻¹' ((euclideanModelEquiv d) ⁻¹' (B : Set _))
    let P := fun x : U ↦ euclideanModelEquiv d (g (π x.val))
    let ν := μ(U,restrictClosed w U,positive_restrictClosed hw U)
    ((μ(X,w,hw).withDensity ρ).map π).restrict D =
      ((ν.withDensity (fun x ↦ ρ x.val)).map P).map (g.symm ∘ (euclideanModelEquiv d).symm) := by
  intro D P ν
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let ι := (Subtype.val : U → X)
  have hι : Measurable ι := continuous_subtype_val.measurable
  have hD : IsOpen D :=
    g.isOpen_inter_preimage (B.isOpen.preimage (euclideanModelEquiv d).continuous)
  have hpre : π ⁻¹' D = (U : Set X) := Set.ext fun x ↦ (hU x).symm
  have hp : Measurable P := by
    refine ((euclideanModelEquiv d).continuous.comp (f := fun x : U ↦ g (π x.val)) ?_).measurable
    exact continuous_iff_continuousAt.mpr fun z ↦
      (g.continuousAt ((hU z.val).mp z.property).1).comp (f := π ∘ ι)
        (hπ.comp continuous_subtype_val).continuousAt
  let θ := ν.withDensity (fun x ↦ ρ x.val)
  have hi : (ν.map ι).withDensity ρ = θ.map ι := by
    ext1 s hs
    rw [withDensity_apply _ hs,Measure.restrict_map hι hs,lintegral_map hρ hι,
      Measure.map_apply hι hs,withDensity_apply _ (hι hs)]
  let L := g.symm ∘ (euclideanModelEquiv d).symm
  let W := (euclideanModelEquiv d).symm ⁻¹' g.target
  have hW := g.open_target.preimage (euclideanModelEquiv d).symm.continuous
  have hL : AEMeasurable L (θ.map P) := by
    have hmem : ∀ᵐ y ∂θ.map P, y ∈ W := by
      refine (ae_map_iff hp.aemeasurable hW.measurableSet).mpr (ae_of_all _ fun x ↦ ?_)
      unfold P
      rw [(euclideanModelEquiv d).symm_apply_apply]
      exact g.map_source ((hU x.val).mp x.property).1
    rw [← Measure.restrict_eq_self_of_ae_mem hmem]
    exact (g.symm.continuousOn.comp (euclideanModelEquiv d).symm.continuous.continuousOn
      (fun _ hy ↦ hy)).aemeasurable hW.measurableSet
  have hLP : L ∘ P = π ∘ ι := by
    funext x
    exact (congrArg g.symm ((euclideanModelEquiv d).symm_apply_apply _)).trans
      (g.left_inv ((hU x.val).mp x.property).1)
  rw [Measure.restrict_map hπ.measurable hD.measurableSet,hpre,
    restrict_withDensity U.isOpen.measurableSet,← hw.map_volume_restrictClosed U,hi,
    Measure.map_map hπ.measurable hι,hL.map_map_of_aemeasurable hp.aemeasurable,hLP]

end LeanGeometry.Kahler
