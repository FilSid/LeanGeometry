module

public import LeanGeometry.GMT.Varifold.Basic
public import LeanGeometry.GMT.Rectifiable.TangentPlane
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Rectifiable varifolds on open sets

Use a measurable graph on the carrier. The tangent is to the unweighted set,
even when the varifold has higher multiplicity. The values of the plane field
away from the carrier never enter the measure. See GMT-stack, *Varifolds
and first variation*, Definition of rectifiable and integral varifolds.
-/

namespace LeanGeometry.GMT.Varifold

open MeasureTheory Set
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- A Borel representative of a rectifiable varifold. The density is extended
by zero off the carrier. Only local integrability inside the domain is required. -/
public structure RepresentsOn (U : Set E) (V : Measure (E × OpenGA.Grassmannian E m))
    (M : Set E) (θ : E → ℝ≥0) (P : E → OpenGA.Grassmannian E m) : Prop where
  varifold : IsOn U V
  subset : M ⊆ U
  measurableSet : MeasurableSet M
  rectifiable : TauCeti.CountablyRectifiable m M
  finiteArea : ∀ K : Set E, IsCompact K → K ⊆ U → μHE[m] (M ∩ K) < ⊤
  measurableDensity : Measurable θ
  integrableDensity : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) U μHE[m]
  positive : ∀ x, 0 < θ x ↔ x ∈ M
  measurablePlane : Measurable P
  tangent : ∀ᵐ x ∂μHE[m], x ∈ M → HasUnitTangentAt M x (P x)
  graph : V = ((μHE[m].restrict M).withDensity (fun x ↦ (θ x : ℝ≥0∞))).map
    (fun x ↦ (x, P x))

variable {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}

/-- Rectifiability with arbitrary positive locally integrable multiplicity. -/
@[expose] public def IsRectifiableOn (U : Set E) (V : Measure (E × OpenGA.Grassmannian E m)) :
    Prop := ∃ M θ P, RepresentsOn U V M θ P

/-- Integrality requires integer multiplicity almost everywhere on the same carrier. -/
@[expose] public def IsIntegralOn (U : Set E) (V : Measure (E × OpenGA.Grassmannian E m)) :
    Prop := ∃ M θ P, RepresentsOn U V M θ P ∧ ∀ᵐ x ∂μHE[m], x ∈ M → ∃ q : ℕ, θ x = q

public theorem IsIntegralOn.rectifiable (h : IsIntegralOn U V) : IsRectifiableOn U V := by
  obtain ⟨M, θ, P, hV, _⟩ := h
  exact ⟨M, θ, P, hV⟩

public theorem RepresentsOn.weight_eq {M : Set E} {θ : E → ℝ≥0} {P : E → OpenGA.Grassmannian E m}
    (h : RepresentsOn U V M θ P) :
    weight V = (μHE[m].restrict M).withDensity (fun x ↦ (θ x : ℝ≥0∞)) := by
  rw [weight, h.graph, Measure.map_map measurable_fst
    (show Measurable (fun x ↦ (x, P x)) from measurable_id.prodMk h.measurablePlane)]
  exact Measure.map_id

/-- An empty carrier represents the zero varifold in any admissible dimension. -/
public theorem isIntegralOn_zero (hU : IsOpen U) (P : OpenGA.Grassmannian E m) :
    IsIntegralOn U (0 : Measure (E × OpenGA.Grassmannian E m)) := by
  refine ⟨∅, fun _ ↦ 0, fun _ ↦ P, ?_, by simp⟩
  exact ⟨by simp [IsOn, weight, hU], empty_subset _, MeasurableSet.empty,
    TauCeti.CountablyRectifiable.empty, by simp, measurable_const,
    locallyIntegrableOn_zero, by simp, measurable_const, by simp, by simp⟩

end LeanGeometry.GMT.Varifold
