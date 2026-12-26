module

import LeanGeometry.Bridges.Grassmannian.Surface
import LeanGeometry.GMT.Varifold.SurfaceVariation
import LeanGeometry.GMT.Varifold.FirstVariation
import Mathlib.Util.AssertNoSorry

/-! Compare the two first variations in the archived surface trial.
Equality of totalized integrals alone gives no local finiteness. -/

open LeanGeometry.Compat LeanGeometry.GMT.Varifold LeanGeometry.Ilmanen1995 MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def onPlanes (q : SurfaceVarifoldPoint E) :=
  (q.1, (surfacePlaneEquiv E).symm q.2)

private theorem trace_eq (X : E → E) (q : SurfaceVarifoldPoint E) :
    tangentialDivergence X (onPlanes q) = surfaceVarifoldDivergence X q := by
  have hp : ((surfacePlaneEquiv E).symm q.2).projection = q.2.val :=
    congrArg Subtype.val ((surfacePlaneEquiv E).apply_symm_apply q.2)
  rw [tangentialDivergence, onPlanes, hp]
  exact LinearMap.trace_comp_comm' (fderiv ℝ X q.1).toLinearMap q.2.val.toLinearMap

variable [MeasurableSpace E] (V : Measure (SurfaceVarifoldPoint E))

private theorem embedding : MeasurableEmbedding (onPlanes (E := E)) :=
  MeasurableEmbedding.id.prodMap
    (surfacePlaneEquiv E).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding

private theorem weight_eq : weight (V.map onPlanes) = surfaceVarifoldMass V := by
  rw [weight, Measure.map_map measurable_fst embedding.measurable]
  rfl

private theorem variation_eq (X : E → E) :
    firstVariation (V.map onPlanes) X = surfaceVarifoldFirstVariation V X := by
  rw [firstVariation, embedding.integral_map]
  simp_rw [trace_eq]
  rfl

variable [BorelSpace E]

example [IsFiniteMeasureOnCompacts V] {X : E → E} (h : ContDiff ℝ 1 X)
    (hs : HasCompactSupport X) :
    Integrable (tangentialDivergence X) (V.map onPlanes) ∧
      firstVariation (V.map onPlanes) X = surfaceVarifoldFirstVariation V X := by
  refine ⟨embedding.integrable_map_iff.mpr ?_, variation_eq V X⟩
  simpa only [Function.comp_def, trace_eq] using
    (continuous_surfaceVarifoldDivergence h).integrable_of_hasCompactSupport
      (μ := V) (hasCompactSupport_surfaceVarifoldDivergence hs)

example : IsStationaryOn univ (V.map onPlanes) ↔
    IsFiniteMeasureOnCompacts V ∧ IsStationarySurfaceVarifold V := by
  constructor
  · rintro ⟨hV, hX⟩
    constructor
    · constructor
      intro K hK
      have hfin := hV.2.2 _ (hK.image continuous_fst) (subset_univ _)
      rw [weight_eq] at hfin
      exact lt_of_le_of_lt (Measure.le_map_apply_image measurable_fst.aemeasurable K) hfin
    · intro X hC hS
      rw [← variation_eq]
      exact hX ⟨hC, hS, subset_univ _⟩
  · rintro ⟨hV, hX⟩
    refine ⟨⟨isOpen_univ, by simp, ?_⟩, ?_⟩
    · intro K hK _
      rw [weight_eq]
      let := isFiniteMeasureOnCompacts_surfaceVarifoldMass V
      exact hK.measure_lt_top
    · intro X h
      rw [variation_eq]
      exact hX X h.1 h.2.1

assert_no_sorry LeanGeometry.Compat.surfacePlaneEquiv
assert_no_sorry LeanGeometry.GMT.Varifold.IsOn.integrable_tangentialDivergence
assert_no_sorry LeanGeometry.Ilmanen1995.hasCompactSupport_surfaceVarifoldDivergence
assert_no_sorry variation_eq
