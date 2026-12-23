module
import LeanGeometry.Compat.Varifold.Plane
import LeanGeometry.GMT.Rectifiable.Density

open LeanGeometry LeanGeometry.GMT LeanGeometry.GMT.Varifold LeanGeometry.Compat
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

-- Any finite real multiplicity, including 1/2, is allowed. The ratio detects its exact value.
example (P : OpenGA.Grassmannian E m) (c : ℝ≥0) {x : E} (hx : x ∈ P.plane) :
    IsStationaryOn univ (c • planeVarifold P) ∧
    MeasureTheory.HasOrthogonalMeanCurvatureOn m univ (toPaperLib (c • planeVarifold P)) 0 ∧
    varifoldLowerDensity m (toPaperLib (c • planeVarifold P)) x = (c : ℝ≥0∞) ∧
    HasDensityAt m (weight (c • planeVarifold P)) x (c : ℝ≥0∞) := by
  have hs : IsStationaryVarifoldOn m univ (toPaperLib (c • planeVarifold P)) := by
    rw [toPaperLib, Measure.map_smul _ measurable_position_projection.aemeasurable]
    have h := toPaperLib_stationary (isStationaryOn_planeVarifold P)
    refine ⟨h.1.smul c, ?_⟩
    intro X hX
    rw [varifoldFirstVariation_def, integral_smul_nnreal_measure]
    exact (congrArg (fun a : ℝ ↦ c • a) (h.2 hX)).trans (smul_zero c)
  have hs' := toPaperLib_stationary_iff.mp hs
  have hw : weight (c • planeVarifold P) = c • weight (planeVarifold P) :=
    Measure.map_smul c measurable_fst.aemeasurable
  have hu : HasDensityAt m (weight (planeVarifold P)) x 1 := by
    rw [weight_planeVarifold]
    exact (hasUnitTangentAt_plane hx).hasDensityAt
  have hd : HasDensityAt m (weight (c • planeVarifold P)) x (c : ℝ≥0∞) := by
    have h := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞)) hu (Or.inr ENNReal.coe_ne_top)
    rw [mul_one] at h
    rw [hw]
    apply h.congr
    intro r
    rw [massRatio, massRatio, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_div_assoc]
  refine ⟨hs', toPaperLib_curvature (GMT.Varifold.hasOrthogonalMeanCurvatureOn_zero_iff.mpr hs'),
    ?_, hd⟩
  rw [toPaperLib_lowerDensity]
  exact tendsto_nhds_unique (hasDensityAt_of_stationary hs' (mem_univ x)) hd
