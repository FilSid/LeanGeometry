module

public import LeanGeometry.Ilmanen1995.MaterialChartArea
public import Mathlib.Geometry.Manifold.ChartedSpace
import LeanGeometry.Ilmanen1995.GlobalMaterialCoarea
import LeanGeometry.Ilmanen1995.MaterialCriticalCoarea

/-! # The induced measure of an ordinary material immersion -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram area in one material chart. Only its open coordinate target
has mass, so the pushforward uses the inverse on its genuine domain. -/
@[expose] public noncomputable def chartImmersionArea
    (e : OpenPartialHomeomorph M Plane) (F : M → E) : Measure M :=
  ((volume.restrict e.target).withDensity
    (fun z ↦ ENNReal.ofReal (Huisken1990.surfaceDensity (F ∘ e.symm) frame z))).map e.symm

/-- The original material measure has its induced Gram density in every
native chart. The chart predicate is meaningful also on an empty source. -/
@[expose] public def IsMaterialImmersionArea [ChartedSpace Plane M]
    (F : M → E) (μ : Measure M) : Prop :=
  ∀ x : M, μ.restrict (chartAt Plane x).source = chartImmersionArea (chartAt Plane x) F

/-- The chart's measure is the original Gram density against any total
inverse that agrees on the genuine open target. -/
public theorem chartImmersionArea_eq_of_inverse
    (e : OpenPartialHomeomorph M Plane) (F : M → E) (p : Plane → M)
    (hInv : EqOn p e.symm e.target) :
    chartImmersionArea e F =
      (volume.withDensity (coareaAreaDensity (F ∘ p) e.target)).map p := by
  let ν := (volume.restrict e.target).withDensity
    (fun z ↦ ENNReal.ofReal (Huisken1990.surfaceDensity (F ∘ e.symm) frame z))
  have hT := ae_restrict_mem (μ := volume) e.open_target.measurableSet
  have hEq : e.symm =ᵐ[ν] p := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact hT.mono fun z hz ↦ (hInv hz).symm
  have hDensity : (fun z ↦ ENNReal.ofReal (Huisken1990.surfaceDensity (F ∘ e.symm) frame z)) =ᵐ[volume.restrict e.target]
        (fun z ↦ ENNReal.ofReal (Huisken1990.surfaceDensity (F ∘ p) frame z)) := by
    filter_upwards [hT] with z hz
    have hGerm : F ∘ e.symm =ᶠ[𝓝 z] F ∘ p :=
      (e.open_target.eventually_mem hz).mono fun w hw ↦ (congrArg F (hInv hw)).symm
    simp only [Huisken1990.surfaceDensity, hGerm.fderiv_eq (𝕜 := ℝ)]
  change ν.map e.symm = _
  rw [Measure.map_congr hEq,coareaAreaDensity,withDensity_indicator e.open_target.measurableSet]
  exact congrArg (Measure.map p) (withDensity_congr_ae hDensity)

section Measurable

variable [BorelSpace M]

private noncomputable def measurableChartInverse (e : OpenPartialHomeomorph M Plane) :
    Plane → M := by
  classical
  exact e.target.piecewise e.symm (fun _ ↦ e.symm (0,0))

private theorem measurable_measurableChartInverse (e : OpenPartialHomeomorph M Plane) :
    Measurable (measurableChartInverse e) := by
  classical
  unfold measurableChartInverse
  exact e.symm.continuousOn.measurable_piecewise continuousOn_const e.open_target.measurableSet

omit [MeasurableSpace M] [BorelSpace M] in
private theorem eqOn_measurableChartInverse (e : OpenPartialHomeomorph M Plane) :
    EqOn (measurableChartInverse e) e.symm e.target := by
  classical
  exact fun z hz ↦ piecewise_eq_of_mem _ _ _ hz

/-- The two intrinsic chart Gram measures agree on a genuine smooth
coordinate overlap. -/
private theorem chartImmersionArea_restrict_overlap
    (e d : OpenPartialHomeomorph M Plane)
    (hTrans : ContDiffOn ℝ 1 (e.symm.trans d) (e.symm.trans d).source)
    (F : M → E) (hF : ContDiffOn ℝ 1 (F ∘ d.symm) d.target) :
    (chartImmersionArea e F).restrict (e.source ∩ d.source) =
      (chartImmersionArea d F).restrict (e.source ∩ d.source) := by
  let p := measurableChartInverse e
  let q := measurableChartInverse d
  have hp := eqOn_measurableChartInverse e
  have hq := eqOn_measurableChartInverse d
  rw [chartImmersionArea_eq_of_inverse e F p hp,chartImmersionArea_eq_of_inverse d F q hq]
  exact restrict_area_eq_of_material_chart_overlap e d hTrans (measurable_measurableChartInverse e)
    (measurable_measurableChartInverse d) hp hq F (hF.congr fun _ hz ↦ congrArg F (hq hz))

private theorem chartImmersionArea_restrict_source
    (e : OpenPartialHomeomorph M Plane) (F : M → E) :
    (chartImmersionArea e F).restrict e.source = chartImmersionArea e F := by
  let p := measurableChartInverse e
  rw [chartImmersionArea_eq_of_inverse e F p (eqOn_measurableChartInverse e)]
  exact withDensity_map_restrict_chart_eq p (measurable_measurableChartInverse e)
    e.open_source.measurableSet
    (fun z hz ↦ by
      change measurableChartInverse e z ∈ e.source
      rw [eqOn_measurableChartInverse e hz]
      exact e.map_target hz) _

/-- A measure with the intended restrictions on a countable chart cover
has the same restrictions on any smoothly compatible immersion chart. -/
private theorem restrict_eq_chartImmersionArea_of_chart_cover
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ i, (a i).source) = univ)
    (F : M → E) {μ : Measure M}
    (hμ : ∀ i, μ.restrict (a i).source = chartImmersionArea (a i) F)
    (e : OpenPartialHomeomorph M Plane)
    (hTrans : ∀ i, ContDiffOn ℝ 1 ((a i).symm.trans e) ((a i).symm.trans e).source)
    (hF : ContDiffOn ℝ 1 (F ∘ e.symm) e.target) :
    μ.restrict e.source = chartImmersionArea e F := by
  apply measure_eq_of_restrict_countable_cover_eq (fun i ↦ (a i).source)
    (fun i ↦ (a i).open_source.measurableSet)
  · rw [hCover,Measure.restrict_univ]
  · rw [hCover,Measure.restrict_univ]
  · intro i
    calc
      (μ.restrict e.source).restrict (a i).source = (μ.restrict (a i).source).restrict e.source := by
        rw [Measure.restrict_restrict (a i).open_source.measurableSet,
          Measure.restrict_restrict e.open_source.measurableSet,inter_comm]
      _ = (chartImmersionArea (a i) F).restrict e.source := by rw [hμ i]
      _ = _ := by
        have h := chartImmersionArea_restrict_overlap (a i) e (hTrans i) F hF
        rw [inter_comm (a i).source e.source,
          ← Measure.restrict_restrict e.open_source.measurableSet,
          chartImmersionArea_restrict_source,
          ← inter_comm (a i).source e.source] at h
        rwa [← Measure.restrict_restrict (a i).open_source.measurableSet,
          chartImmersionArea_restrict_source] at h

/-- One countable compatible cover with the prescribed local area
identifies the original Gram measure in every native chart. -/
public theorem isMaterialImmersionArea_of_chart_cover [ChartedSpace Plane M]
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ i, (a i).source) = univ)
    (F : M → E) {μ : Measure M}
    (hμ : ∀ i, μ.restrict (a i).source = chartImmersionArea (a i) F)
    (hTrans : ∀ i x, ContDiffOn ℝ 1 ((a i).symm.trans (chartAt Plane x))
      ((a i).symm.trans (chartAt Plane x)).source)
    (hF : ∀ x, ContDiffOn ℝ 1 (F ∘ (chartAt Plane x).symm) (chartAt Plane x).target) :
    IsMaterialImmersionArea F μ :=
  fun x ↦ restrict_eq_chartImmersionArea_of_chart_cover a hCover F hμ
    (chartAt Plane x) (fun i ↦ hTrans i x) (hF x)

variable [ChartedSpace Plane M] [SecondCountableTopology M]

private theorem exists_countable_chartAt_cover [Nonempty M] :
    ∃ p : ℕ → M, (⋃ i, (chartAt Plane (p i)).source) = univ := by
  let U (x : M) := (chartAt Plane x).source
  have hAll : (⋃ x, U x) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x,mem_chart_source Plane x⟩
  obtain ⟨p,_,_,h⟩ := exists_countable_measurable_partition_of_open_cover U
    (fun x ↦ (chartAt Plane x).open_source)
  rw [iUnion_disjointed,hAll] at h
  exact ⟨p,h⟩

/-- The intrinsic area predicate determines at most one measure, including
on the empty material surface. -/
public theorem IsMaterialImmersionArea.measure_eq {F : M → E} {μ ν : Measure M}
    (hμ : IsMaterialImmersionArea F μ) (hν : IsMaterialImmersionArea F ν) : μ = ν := by
  classical
  cases isEmpty_or_nonempty M with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    obtain ⟨p,hCover⟩ := exists_countable_chartAt_cover (M := M)
    apply measure_eq_of_restrict_countable_cover_eq (fun i ↦ (chartAt Plane (p i)).source)
      (fun i ↦ (chartAt Plane (p i)).open_source.measurableSet)
    · rw [hCover,Measure.restrict_univ]
    · rw [hCover,Measure.restrict_univ]
    · exact fun i ↦ (hμ (p i)).trans (hν (p i)).symm

end Measurable

end LeanGeometry.Ilmanen1995
