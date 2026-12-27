module

public import LeanGeometry.KahlerRicciFlow.RescaledLimit

/-! # Local bounds from smooth convergence on compact sets -/

public section
namespace KAWA
open Set Filter Metric
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- Smooth convergence implies local bounds of every finite order, with the
starting time and the constant both allowed to depend on the compact set. -/
theorem SmoothLimitOn.local_bounds {U : TopologicalSpace.Opens X}
    {w : ℝ → ↥(closedForms n X)} {L : RawForm n X} (h : SmoothLimitOn U w L)
    (e : Chart n X) (m : ℕ) (K : Set V) (hK : IsCompact K)
    (hs : K ⊆ e.val.target ∩ e.val.symm ⁻¹' (U : Set X)) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m ((w t).val e) z‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ m (L e)) K := fun z hz ↦
    (((h e).1 z (hs hz)).continuousAt_iteratedFDeriv (k := m) (by simp)).continuousWithinAt
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hc
  have ht := (h e).2 m K hK hs
  refine ⟨A+1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with t h' z hz
  have hd := h' z hz
  rw [dist_comm,dist_eq_norm] at hd
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hd.le)).trans
    (add_le_add_left (hA z hz) 1)

end KAWA
