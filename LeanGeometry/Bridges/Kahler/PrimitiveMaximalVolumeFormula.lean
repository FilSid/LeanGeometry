module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeGlue
public import LeanGeometry.Bridges.Kahler.PositiveVolumeChart

/-! # Positive volume measure in maximal holomorphic charts -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem preferred_measure (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (c : ℝ) (hc : ∀ (p : X),
      let a := euclideanChart (achart V(n) p)
      (hw.measureOfVolume Ω).restrict a.source =
        ((volume.restrict a.target).withDensity (fun y ↦ ENNReal.ofReal
          (c * Ω.density (achart V(n) p) ((euclideanModelEquiv n).symm y)))).map a.symm)
    (p : X) :
    (hw.measureOfVolume Ω).restrict (chartAt V(n) p).source =
      maximalChartVolume Ω (chartAt V(n) p) c := by
  let e := achart V(n) p
  let a := euclideanChart e
  have h := hc p
  change (hw.measureOfVolume Ω).restrict a.source = _ at h ⊢
  rw [h]
  change (((volume.restrict a.target).withDensity (fun y ↦ ENNReal.ofReal
    (c * Ω.density e ((euclideanModelEquiv n).symm y)))).map a.symm) =
    (((volume.restrict a.target).withDensity (maximalVolumeWeight Ω e.val c)).map a.symm)
  apply congrArg (Measure.map a.symm)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem a.open_target.measurableSet] with q hq
  have hx : a.symm q ∈ e.val.source := a.map_target hq
  have hq' : q ∈ (maximalEuclideanChart e.val).target := hq
  rw [maximalVolumeWeight_apply Ω e.val c hq']
  change ENNReal.ofReal (c * Ω.density e ((euclideanModelEquiv n).symm q)) =
    ENNReal.ofReal (c * Ω.atlasDensity e.val (a.symm q))
  rw [Ω.atlasDensity_eq (subset_maximalAtlas e.property) hx e hx, canonicalTransition_self hx,
    map_one, one_mul]
  have he : e.val (a.symm q) = (euclideanModelEquiv n).symm q := e.val.right_inv hq
  rw [he]

/-- The factor from converting complex density to Euclidean volume in
any maximal holomorphic chart is exactly 2^n. -/
theorem IsPositiveForm.measureOfVolume_maximalChart
    (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X) :
    letI : MeasurableSpace X := borel X
    (hw.measureOfVolume Ω).restrict z.source = maximalChartVolume Ω z (2 ^ n) := by
  let c := (2 : ℝ) ^ n
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V(n) X
  obtain ⟨s, hs, hcover⟩ : ∃ s : Set X, s.Countable ∧ ⋃ x ∈ s, (chartAt V(n) x).source = univ :=
    countable_cover_nhds_of_sigmaCompact fun x : X ↦ chart_source_mem_nhds V(n) x
  have : Countable s := hs.to_subtype
  have hloc (p : s) : ((hw.measureOfVolume Ω).restrict z.source).restrict (chartAt V(n) p.val).source =
      (maximalChartVolume Ω z c).restrict (chartAt V(n) p.val).source := by
    rw [Measure.restrict_comm (chartAt V(n) p.val).open_source.measurableSet,
      preferred_measure hw Ω c (hw.measureOfVolume_chart Ω) p.val]
    exact (maximalChartVolume_overlap Ω c hz (chart_mem_maximalAtlas p.val)).symm
  have heq := (Measure.restrict_iUnion_congr).2 hloc
  rw [iUnion_subtype, hcover, Measure.restrict_univ, Measure.restrict_univ] at heq
  exact heq

/-- One dimension-dependent constant works for every maximal holomorphic
chart and every positive volume, independently of the reference form. -/
theorem exists_measureOfVolume_maximalChart (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
      [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X]
      {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
      (z : OpenPartialHomeomorph X V(n)) (_hz : z ∈ maximalAtlas I(n) ω X),
      letI : MeasurableSpace X := borel X
      (hw.measureOfVolume Ω).restrict z.source = maximalChartVolume Ω z c := by
  exact ⟨2 ^ n, pow_pos zero_lt_two n, fun {_} _ _ _ _ _ {_} hw Ω z hz ↦
    hw.measureOfVolume_maximalChart Ω z hz⟩

/-- Density in a maximal holomorphic chart, including the real volume factor. -/
theorem IsPositiveForm.measureOfVolume_maximalChart_density
    (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X) :
    letI : MeasurableSpace X := borel X
    let a := maximalEuclideanChart z
    (hw.measureOfVolume Ω).restrict z.source =
      ((MeasureTheory.volume.restrict a.target).withDensity (fun q ↦ ENNReal.ofReal
        (2 ^ n * Ω.atlasDensity z (a.symm q)))).map a.symm := by
  let c := (2 : ℝ) ^ n
  let a := maximalEuclideanChart z
  rw [hw.measureOfVolume_maximalChart Ω z hz]
  change (((MeasureTheory.volume.restrict a.target).withDensity (maximalVolumeWeight Ω z c)).map a.symm) = _
  apply congrArg (Measure.map a.symm)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem a.open_target.measurableSet] with q hq
  exact maximalVolumeWeight_apply Ω z c hq

/-- The maximal-chart formula with its density written explicitly. -/
theorem exists_measureOfVolume_maximalChart_density (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
      [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X]
      {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
      (z : OpenPartialHomeomorph X V(n)) (_hz : z ∈ maximalAtlas I(n) ω X),
      letI : MeasurableSpace X := borel X
      let a := maximalEuclideanChart z
      (hw.measureOfVolume Ω).restrict z.source =
        ((volume.restrict a.target).withDensity (fun q ↦ ENNReal.ofReal
          (c * Ω.atlasDensity z (a.symm q)))).map a.symm := by
  exact ⟨2 ^ n, pow_pos zero_lt_two n, fun {_} _ _ _ _ _ {_} hw Ω z hz ↦
    hw.measureOfVolume_maximalChart_density Ω z hz⟩

end LeanGeometry.Kahler
