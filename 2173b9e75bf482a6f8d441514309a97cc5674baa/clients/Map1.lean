import LeanGeometry.GMT.Varifold.Basic

open MeasureTheory LeanGeometry.GMT.Varifold

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {m : ℕ} (V : Measure (E × OpenGA.Grassmannian E m))
    {U : Set E} (hU : MeasurableSet U) :
    weight (V.restrict (Prod.fst ⁻¹' U)) = (weight V).restrict U :=
  (Measure.restrict_map (μ := V) measurable_fst hU).symm
