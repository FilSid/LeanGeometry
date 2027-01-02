module

public import LeanGeometry.Ilmanen1995.ExcisedSliceTransversality
import LeanGeometry.Ilmanen1995.ExcisedSliceExhaustion

/-! # Excised material surfaces along the given sequence

Ilmanen (1995), §4, Theorem 1(iii), pp. 21 and 24. The radii exhaust the
complement of the concentration set while retaining the original slice
indices. This selection imposes no seam constraints or comparison map.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M N E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Regular cuts on both maps, with the open part of each compact material
surface specified over all of `Q`. The buffer records the chart caps and
the finite set of centers in the closed outer ball. -/
public structure IsExcisedMaterialSequence (Q : Set E) (cap : E → ℝ)
    (F : ℕ → M → E) (G : N → E) (R : ℕ → ℝ) (r : ℕ → E → ℝ)
    (P : ℕ → CompactSmoothSubsurface M ∞) : Prop where
  outer_mono : StrictMono R
  outer_tendsto : Tendsto R atTop atTop
  outer_pos : ∀ n, 0 < R n
  inner : ∀ q ∈ Q, (∀ n, 0 < r n q) ∧ StrictAnti (fun n ↦ r n q) ∧
    Tendsto (fun n ↦ r n q) atTop (𝓝 0)
  exhausts : ∀ K : Set E, IsCompact K → K ⊆ Qᶜ →
    ∀ᶠ n in atTop, K ⊆ ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
  carrier : ∀ n, (P n).carrier = F n ⁻¹' (closedBall 0 (R n) \ ⋃ q ∈ Q, ball q (r n q))
  open_part : ∀ n, (P n).carrier \ (P n).ambientBoundary =
    F n ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))
  cuts : ∀ n, ∃ a b δ A, ExcisedSliceBuffer Q cap A a b δ ∧ R n ∈ Ioo a b ∧
    (∀ q ∈ Q, r n q ∈ Ioo (δ / 2) δ) ∧
    ∀ y ρ, (y = 0 ∧ ρ = R n) ∨ (y ∈ A ∧ ρ = r n y) →
      (∀ x, dist (F n x) y ^ 2 = ρ ^ 2 → mvfderiv IP (fun z ↦ dist (F n z) y ^ 2) x ≠ 0) ∧
      (∀ x, dist (G x) y ^ 2 = ρ ^ 2 → mvfderiv IP (fun z ↦ dist (G z) y ^ 2) x ≠ 0)

/-- Select the transverse radii for each prescribed material map, without
passing to a subsequence or assuming a cover by seam balls. -/
public theorem exists_excisedMaterialSequence
    [LindelofSpace M] [LindelofSpace N] [IsManifold IP ∞ M] [IsManifold IP ∞ N]
    [ProperSpace E] {Q : Set E} {cap : E → ℝ} {F : ℕ → M → E} {G : N → E}
    (hfin : ∀ L : ℝ, 0 ≤ L → (Q ∩ closedBall 0 L).Finite)
    (hclosed : IsClosed Q) (hcap : ∀ q ∈ Q, 0 < cap q)
    (hF : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (F j)) (hproper : ∀ j, IsProperMap (F j))
    (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G) :
    ∃ R r P, IsExcisedMaterialSequence Q cap F G R r P := by
  obtain ⟨a, b, δ, A, hbuf, hsep, hstep, ha, hδ⟩ := exists_excisedSliceBuffer_sequence hfin hcap
  choose R hR r hr hout hin P hK hU using fun n ↦
    (hbuf n).exists_transverse_excisedSlice (hF n) (hproper n) hG
      (∅ : Finset Unit) (fun _ ↦ 0) (fun _ ↦ 0) (by simp)
      (by rw [Finset.sum_empty]
          exact lt_min (sub_pos.mpr (hbuf n).lt) (half_pos (hbuf n).width_pos))
  obtain ⟨hm, ht, hi, he⟩ := excisedSlice_exhaustion hclosed hsep hstep ha hδ hR hr
  refine ⟨R, r, P, hm, ht, fun n ↦ (hbuf n).a_pos.trans (hR n).1,
    fun q hq ↦ ⟨fun n ↦ (half_pos (hbuf n).width_pos).trans (hr n q hq).1, hi q hq⟩,
    he, hK, hU, ?_⟩
  intro n
  refine ⟨a n, b n, δ n, A n, hbuf n, hR n, hr n, ?_⟩
  rintro y ρ (⟨rfl, rfl⟩ | ⟨hy, rfl⟩)
  · exact ⟨(hout n).material, (hout n).limit⟩
  · exact ⟨(hin n y hy).material, (hin n y hy).limit⟩

end LeanGeometry.Ilmanen1995
