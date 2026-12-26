module

public import LeanGeometry.Bridges.Rectifiable.Cone
public import LeanGeometry.Bridges.Varifold.Basic
public import LeanGeometry.GMT.Varifold.Integral

/-! # From unit tangent blow-ups to integral varifolds in PaperLib -/

namespace LeanGeometry.Compat

open MeasureTheory GMT.Varifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- Retain the carrier and multiplicity. The pointwise cone condition follows
from the unit blow-up, so the integer varifold needs no additional witness. -/
public theorem toPaperLib_integral {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}
    (hm : 0 < m) (h : IsIntegralOn U V) : IsIntegralVarifoldOn m U (toPaperLib V) := by
  obtain ⟨M, θ, P, hr, hθ⟩ := h
  refine ⟨toPaperLib_varifold hr.varifold, M, θ, fun x ↦ (P x).projection,
    hr.subset, hr.measurableSet, hr.rectifiable, hr.measurableDensity,
    hr.integrableDensity, hr.positive, hθ,
    OpenGA.Grassmannian.continuous_projection.measurable.comp hr.measurablePlane, ?_, ?_⟩
  · filter_upwards [hr.tangent] with x hx hM
    exact ⟨(P x).plane, approximateTangentPlaneAt_of_unit hm (hx hM), rfl⟩
  · rw [toPaperLib, hr.graph, Measure.map_map measurable_position_projection
      (show Measurable (fun x ↦ (x, P x)) from measurable_id.prodMk hr.measurablePlane)]
    rfl

end LeanGeometry.Compat
