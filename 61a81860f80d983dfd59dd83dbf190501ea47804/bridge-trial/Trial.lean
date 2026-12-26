module

public import LeanGeometry.Compat.Grassmannian.Surface
public import LeanGeometry.GMT.Varifold.SurfaceVariation
public import LeanGeometry.GMT.Varifold.FirstVariation

/-! # First variation in the two models of a surface varifold -/

namespace LeanGeometry.Compat

open MeasureTheory Set GMT.Varifold Ilmanen1995

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Changing from a projection to its plane reverses the order of the two factors
inside the trace, without changing the tangential divergence. -/
public theorem tangentialDivergence_surfacePlaneEquiv_symm (X : E → E)
    (q : SurfaceVarifoldPoint E) :
    tangentialDivergence X (q.1, (surfacePlaneEquiv E).symm q.2) =
      surfaceVarifoldDivergence X q := by
  have hp : ((surfacePlaneEquiv E).symm q.2).projection = q.2.val :=
    congrArg Subtype.val ((surfacePlaneEquiv E).apply_symm_apply q.2)
  rw [tangentialDivergence, hp]
  exact LinearMap.trace_comp_comm' (fderiv ℝ X q.1).toLinearMap q.2.val.toLinearMap

variable [MeasurableSpace E]

private theorem measurableEmbedding_surfacePlaneEquiv_symm :
    MeasurableEmbedding (fun q : SurfaceVarifoldPoint E ↦ (q.1, (surfacePlaneEquiv E).symm q.2)) :=
  MeasurableEmbedding.id.prodMap
    (surfacePlaneEquiv E).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding

/-- Replacing the second coordinate leaves spatial mass unchanged. -/
public theorem weight_map_surfacePlaneEquiv_symm (V : Measure (SurfaceVarifoldPoint E)) :
    weight (V.map fun q ↦ (q.1, (surfacePlaneEquiv E).symm q.2)) = surfaceVarifoldMass V := by
  rw [weight, Measure.map_map measurable_fst measurableEmbedding_surfacePlaneEquiv_symm.measurable]
  rfl

/-- Agreement holds for all fields under the totalized integral convention. -/
public theorem firstVariation_map_surfacePlaneEquiv_symm (V : Measure (SurfaceVarifoldPoint E))
    (X : E → E) :
    firstVariation (V.map fun q ↦ (q.1, (surfacePlaneEquiv E).symm q.2)) X =
      surfaceVarifoldFirstVariation V X := by
  rw [firstVariation, measurableEmbedding_surfacePlaneEquiv_symm.integral_map]
  simp_rw [tangentialDivergence_surfacePlaneEquiv_symm]
  rfl

/-- On the whole ambient space the general definition adds exactly the condition
of finite mass on compact sets to the surface stationarity identity. -/
public theorem isStationaryOn_univ_map_surfacePlaneEquiv_symm_iff [BorelSpace E]
    (V : Measure (SurfaceVarifoldPoint E)) :
    IsStationaryOn univ (V.map fun q ↦ (q.1, (surfacePlaneEquiv E).symm q.2)) ↔
      IsFiniteMeasureOnCompacts V ∧ IsStationarySurfaceVarifold V := by
  constructor
  · rintro ⟨hV, hX⟩
    constructor
    · constructor
      intro K hK
      have hfin := hV.2.2 _ (hK.image continuous_fst) (subset_univ _)
      rw [weight_map_surfacePlaneEquiv_symm] at hfin
      exact lt_of_le_of_lt (Measure.le_map_apply_image measurable_fst.aemeasurable K) hfin
    · intro X hC hS
      rw [← firstVariation_map_surfacePlaneEquiv_symm]
      exact hX ⟨hC, hS, subset_univ _⟩
  · rintro ⟨hV, hX⟩
    refine ⟨⟨isOpen_univ, by simp, ?_⟩, ?_⟩
    · intro K hK _
      rw [weight_map_surfacePlaneEquiv_symm]
      let := isFiniteMeasureOnCompacts_surfaceVarifoldMass V
      exact hK.measure_lt_top
    · intro X h
      rw [firstVariation_map_surfacePlaneEquiv_symm]
      exact hX X h.1 h.2.1

end LeanGeometry.Compat
