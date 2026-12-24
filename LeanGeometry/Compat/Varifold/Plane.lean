module

public import LeanGeometry.Compat.Varifold.Density
public import LeanGeometry.GMT.Varifold.Integral
import PaperLib.MeasureTheory.Geometric.VarifoldExcess
import TauCeti.Geometry.MeasureTheory.Rectifiable.Subspace

/-! # A stationary linear plane of unit multiplicity

Transfer the first variation calculation from PaperLib. Establish integrality
with the unit blow-up tangent at every point of the plane.
-/

namespace LeanGeometry.Compat

open Filter MeasureTheory Set GMT GMT.Varifold
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- Lift the area measure of a plane by its constant tangent field. -/
@[expose] public noncomputable def planeVarifold (P : OpenGA.Grassmannian E m) :
    Measure (E × OpenGA.Grassmannian E m) :=
  ((μHE[m] : Measure E).restrict (P.plane : Set E)).map fun x ↦ (x, P)

public theorem toPaperLib_planeVarifold (P : OpenGA.Grassmannian E m) :
    toPaperLib (planeVarifold P) = flatPlaneVarifold m P.plane := by
  rw [toPaperLib, planeVarifold, Measure.map_map measurable_position_projection
    (show Measurable (fun x : E ↦ (x, P)) from measurable_id.prodMk measurable_const)]
  rfl

@[simp] public theorem weight_planeVarifold (P : OpenGA.Grassmannian E m) :
    weight (planeVarifold P) = (μHE[m] : Measure E).restrict (P.plane : Set E) := by
  rw [← toPaperLib_weight, toPaperLib_planeVarifold,
    varifoldWeight_flatPlaneVarifold _ P.finrank_plane]

public theorem planeVarifold_ne_zero (P : OpenGA.Grassmannian E m) : planeVarifold P ≠ 0 := by
  have h := weight_planeVarifold P
  rw [restrict_plane_eq_map] at h
  have ha : (μHE[Module.finrank ℝ P.plane] : Measure P.plane).IsAddHaarMeasure := inferInstance
  rw [P.finrank_plane] at ha
  intro hz
  have hu := congrArg (fun μ : Measure E ↦ μ univ) h
  simp [hz, weight, Measure.map_apply measurable_subtype_coe] at hu
  exact (isOpen_univ.measure_pos (μHE[m] : Measure P.plane) univ_nonempty).ne hu

public theorem isStationaryOn_planeVarifold (P : OpenGA.Grassmannian E m) :
    IsStationaryOn univ (planeVarifold P) := by
  rw [← toPaperLib_stationary_iff, toPaperLib_planeVarifold]
  exact isStationaryVarifoldOn_flatPlaneVarifold P.plane P.finrank_plane

/-- Integrality in the blow-up convention follows from the intrinsic tangent plane. -/
public theorem isIntegralOn_planeVarifold (P : OpenGA.Grassmannian E m) :
    IsIntegralOn univ (planeVarifold P) := by
  let M : Set E := P.plane
  have hM : MeasurableSet M := P.plane.isClosed_of_finiteDimensional.measurableSet
  have hV := (isStationaryOn_planeVarifold P).1
  have hfin (K : Set E) (hK : IsCompact K) : μHE[m] (M ∩ K) < ⊤ := by
    rw [inter_comm, ← Measure.restrict_apply hK.measurableSet, show M = (P.plane : Set E) from rfl,
      ← weight_planeVarifold]
    exact hV.2.2 K hK (subset_univ K)
  refine ⟨M, M.indicator 1, fun _ ↦ P, ?_, Eventually.of_forall fun x hx ↦ ⟨1, by simp [hx]⟩⟩
  refine ⟨hV, subset_univ _, hM, ?_, fun K hK _ ↦ hfin K hK, measurable_const.indicator hM,
    ?_, ?_, measurable_const, Eventually.of_forall (fun _ hx ↦ hasUnitTangentAt_plane hx), ?_⟩
  · simpa only [P.finrank_plane] using P.plane.countablyRectifiable
  · have hθ : (fun x ↦ ((M.indicator 1 x : ℝ≥0) : ℝ)) = M.indicator 1 := by
      ext x
      by_cases hx : x ∈ M <;> simp [hx]
    rw [hθ, locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro K hK
    rw [integrableOn_indicator_iff hM.nullMeasurableSet]
    exact integrableOn_const (hfin K hK).ne
  · intro x
    by_cases hx : x ∈ M <;> simp [hx]
  · have hθ : (fun x ↦ ((M.indicator 1 x : ℝ≥0) : ℝ≥0∞)) = M.indicator 1 := by
      ext x
      by_cases hx : x ∈ M <;> simp [hx]
    rw [hθ, withDensity_indicator_one hM, Measure.restrict_restrict hM, inter_self]
    rfl

end LeanGeometry.Compat
