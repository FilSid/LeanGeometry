module

import LeanGeometry.KahlerRicciFlow.ChartInverseBound
import Mathlib.Util.AssertNoSorry

open KAWA Matrix Complex Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise

assert_no_sorry KAWA.exists_metric_inverse_bound

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hb : IsKahler b) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target) {N : ℝ} (hN : 0 < N) :
    ∃ M : ℝ, 0 < M ∧ ∀ g : ↥(closedForms n X), IsKahler g → ∀ z ∈ K,
      (∀ v : V, N⁻¹ * b.val e z ![v, I • v] ≤ g.val e z ![v, I • v] ∧
        g.val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ‖metricMatrix g e z‖ ≤ M ∧ ‖(metricMatrix g e z)⁻¹‖ ≤ M :=
  exists_metric_inverse_bound hb e hK hs hN

-- A mixed weight in tensor contraction has one bound for the entire family.
example (hb : IsKahler b) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (T : ℝ),
      (∀ t ∈ Ico 0 T, IsKahler (w t)) →
      (∀ t ∈ Ico 0 T, ∀ z ∈ K, ∀ v : V,
        N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
        (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ K, ∀ a l i j : Fin n,
        let G := metricMatrix (w t) e z
        ‖G⁻¹ a l * G i j‖ ≤ C := by
  obtain ⟨M,hM,hm⟩ := exists_metric_inverse_bound hb e hK hs hN
  refine ⟨M * M, mul_pos hM hM, ?_⟩
  intro w T hw h t ht z hz a l i j G
  obtain ⟨hG,hi⟩ := hm _ (hw t ht) z hz (h t ht z hz)
  rw [norm_mul]
  exact mul_le_mul ((Matrix.norm_apply_le_norm _).trans hi)
    ((Matrix.norm_apply_le_norm _).trans hG) (norm_nonneg _) hM.le
