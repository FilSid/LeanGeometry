module

import LeanGeometry.GMT.Varifold.Basic

open LeanGeometry.GMT.Varifold MeasureTheory

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {m : ℕ} (μ : Measure A)
    {F : A → E} {T : A → OpenGA.Grassmannian E m}

example (hF : Measurable F) (hT : Measurable T) :
    weight (μ.map (fun x ↦ (F x, T x))) = μ.map F :=
  Measure.fst_map_prodMk hF hT

example (hF : AEMeasurable F μ) (hT : AEMeasurable T μ) :
    weight (μ.map (fun x ↦ (F x, T x))) = μ.map F :=
  Measure.fst_map_prodMk₀ hF hT

#print axioms MeasureTheory.Measure.fst_map_prodMk
#print axioms MeasureTheory.Measure.fst_map_prodMk₀
