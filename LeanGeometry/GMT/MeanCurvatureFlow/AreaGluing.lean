module

public import LeanGeometry.Huisken1990.InducedMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Gluing chart integrals of induced area -/

namespace LeanGeometry.GMT.MeanCurvatureFlow

open Set Function MeasureTheory
open LeanGeometry.Huisken1990

variable {m n : ℕ} {P E : Type*} [TopologicalSpace P] [CompactSpace P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite partition of unity converts the genuine induced-area integral
into the sum of its material-coordinate integrals. -/
public theorem inducedMeasure_integral_eq_sum_chart
    (C : MaterialCoordinates m n P) (ho : ∀ i, Topology.IsOpenEmbedding (C.chart i))
    (F : P → E) (hF : ∀ i, ContDiff ℝ 1 (F ∘ C.chart i))
    (w : Fin m → P → ℝ) (hw : ∀ i, Continuous (w i))
    (hsub : ∀ i, tsupport (w i) ⊆ range (C.chart i))
    (hpart : ∀ p, ∑ i, w i p = 1)
    (f : P → ℝ) (hf : Continuous f) :
    (∫ p, f p ∂(C.inducedMeasure F)) =
      ∑ i, ∫ x, C.density F i x * (w i (C.chart i x) * f (C.chart i x)) := by
  let := C.finite_inducedMeasure ho F hF
  have hint (i : Fin m) : Integrable (fun p ↦ w i p * f p) (C.inducedMeasure F) :=
    ((hw i).mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ p, ∑ i, w i p * f p ∂(C.inducedMeasure F) := by
      apply integral_congr_ae
      filter_upwards with p
      rw [← Finset.sum_mul, hpart, one_mul]
    _ = ∑ i, ∫ p, w i p * f p ∂(C.inducedMeasure F) := by
      rw [integral_finsetSum _ (fun i _ ↦ hint i)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact C.integral_inducedMeasure F hF i _ (fun p hp ↦ hsub i (subset_tsupport _ (by
        intro hz
        apply hp
        simp only [hz, zero_mul])))

end LeanGeometry.GMT.MeanCurvatureFlow
