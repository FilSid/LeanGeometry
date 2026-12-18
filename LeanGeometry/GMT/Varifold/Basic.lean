module

public import OpenGACompat.GeometricMeasureTheory.Grassmannian
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Varifolds on open subsets of a Euclidean space

The measure lives on positions and unoriented planes. Only compact sets inside
the open set need finite weight. This permits unbounded mass at its boundary.
See GMT-stack, *Varifolds and first variation*, Definition of varifold and weight.
-/

namespace LeanGeometry.GMT.Varifold

open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ}

/-- Spatial weight, including multiplicity. -/
@[expose] public noncomputable def weight (V : Measure (E × OpenGA.Grassmannian E m)) :
    Measure E := V.map Prod.fst

/-- For Borel measures this gives the local Radon condition inside the open domain.
The weight assigns zero mass to its complement.
No condition on the topological support at the boundary is imposed. -/
@[expose] public def IsOn (U : Set E) (V : Measure (E × OpenGA.Grassmannian E m)) : Prop :=
  IsOpen U ∧ weight V Uᶜ = 0 ∧ ∀ K : Set E, IsCompact K → K ⊆ U → weight V K < ⊤

public theorem weight_apply (V : Measure (E × OpenGA.Grassmannian E m)) {A : Set E}
    (hA : MeasurableSet A) : weight V A = V (Prod.fst ⁻¹' A) :=
  Measure.map_apply measurable_fst hA

end LeanGeometry.GMT.Varifold
