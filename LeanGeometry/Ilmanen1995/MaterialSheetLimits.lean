module

public import LeanGeometry.Ilmanen1995.LabeledMaterialCuts

/-! # Material witnesses for prescribed-scale sheet limits

One subsequence realizes the whole family. On the specified open ball each
material subset is relatively open and closed in the preimage. Its area and
tangent marks are taken before identifying distinct material points.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Metric Set

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {m : ℕ}

/-- Simultaneous convergence of whole material pieces on the indicated ball. -/
@[expose] public def HasMaterialSheetLimits (S : ℕ → ProperImmersedSurfaceSlice M E)
    (p : E) (s : ℝ) {m : ℕ} (V : Fin m → Measure (SurfaceVarifoldPoint E)) : Prop :=
  ∃ (φ : ℕ → ℕ) (A : ℕ → Fin m → Set M), StrictMono φ ∧
    (∀ n j, IsClosed (A n j) ∧ IsOpen (A n j ∩ (S (φ n)).position ⁻¹' ball p s)) ∧
    ∀ j, VagueMeasureTendsto (fun n ↦ (S (φ n)).partVarifold (A n j)) atTop (V j)

/-- The same marked measures work over any smaller ball. -/
public theorem HasMaterialSheetLimits.mono {S : ℕ → ProperImmersedSurfaceSlice M E}
    {p : E} {s r : ℝ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (h : HasMaterialSheetLimits S p s V) (hr : r ≤ s) : HasMaterialSheetLimits S p r V := by
  obtain ⟨φ, A, hφ, hA, hv⟩ := h
  refine ⟨φ, A, hφ, fun n j ↦ ⟨(hA n j).1, ?_⟩, hv⟩
  have ho := (hA n j).2.inter ((isOpen_ball (x := p) (ε := r)).preimage (S (φ n)).proper.continuous)
  rw [inter_assoc, inter_eq_self_of_subset_right (preimage_mono (ball_subset_ball hr))] at ho
  exact ho

end LeanGeometry.Ilmanen1995
