module
import LeanGeometry.Compat.Varifold.Integral
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Compat LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}

-- No ambient codimension, extra domain hypothesis or selected graph at the call site.
example (hm : 0 < m) (h : IsIntegralOn U V) :
    IsIntegralVarifoldOn m U (V.map (fun p ↦ (p.1, p.2.plane.starProjection))) :=
  toPaperLib_integral hm h

-- A client observing both coordinates, with any measurable angular gate.
-- The original representative and density determine the transported cylinder masses.
example {M : Set E} {θ : E → ℝ≥0} {P : E → OpenGA.Grassmannian E m}
    (hm : 0 < m) (hr : RepresentsOn U V M θ P)
    (hi : ∀ᵐ x ∂μHE[m], x ∈ M → ∃ q : ℕ, θ x = q) :
    let ν := (μHE[m].restrict M).withDensity (fun x ↦ (θ x : ℝ≥0∞))
    IsIntegralVarifoldOn m U (toPaperLib V) ∧
      varifoldWeight m (toPaperLib V) = ν ∧
      ∀ A : Set E, MeasurableSet A → ∀ B : Set (E →L[ℝ] E), MeasurableSet B →
        toPaperLib V (A ×ˢ B) = ν (A ∩ {x | (P x).plane.starProjection ∈ B}) := by
  intro ν
  refine ⟨toPaperLib_integral hm ⟨M, θ, P, hr, hi⟩,
    (toPaperLib_weight V).trans hr.weight_eq, ?_⟩
  intro A hA B hB
  rw [toPaperLib, Measure.map_apply measurable_position_projection (hA.prod hB), hr.graph,
    Measure.map_apply (show Measurable fun x ↦ (x, P x) from
      measurable_id.prodMk hr.measurablePlane)
      (measurable_position_projection (hA.prod hB))]
  rfl

assert_no_sorry LeanGeometry.Compat.toPaperLib_integral
#print axioms LeanGeometry.Compat.toPaperLib_integral
#print axioms LeanGeometry.Compat.toPaperLib_weight

-- Outside the source dimension range there is an actual failure of reversal.
-- PaperLib needs no global choice of a plane to represent an empty carrier.
example (h : Module.finrank ℝ E < m) :
    let Z := (0 : Measure (E × OpenGA.Grassmannian E m))
    IsIntegralVarifoldOn m univ (toPaperLib Z) ∧ ¬ IsIntegralOn univ Z := by
  intro Z
  constructor
  · rw [show toPaperLib Z = 0 by simp [toPaperLib, Z]]
    refine ⟨⟨isOpen_univ, by simp, by simp⟩, ∅, 0, 0, empty_subset _,
      MeasurableSet.empty, TauCeti.CountablyRectifiable.empty, measurable_zero,
      locallyIntegrableOn_zero, by simp, by simp, measurable_zero, by simp, by simp⟩
  · rintro ⟨_, _, P, _⟩
    exact h.not_ge ((P 0).finrank_plane ▸ (P 0).plane.finrank_le)
