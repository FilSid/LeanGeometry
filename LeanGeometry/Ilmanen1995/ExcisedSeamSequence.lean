module

public import LeanGeometry.Ilmanen1995.ExcisedMaterialSequence
import LeanGeometry.Ilmanen1995.ExcisedSliceExhaustion

/-! # A common subsequence for seam avoidance and regular cuts

In the setting of Ilmanen (1995), §4, pp. 24–25, the seam balls can
depend on both the buffered region and the material index. At each stage
we first select the index and balls, then the exact transverse radii.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M N E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Arbitrarily late seam covers of sufficiently small total diameter suffice.
The predicate `H` records additional data about the chosen balls, indexed by
the stage, original material index, and buffer, before the final radii are fixed. -/
public theorem exists_excisedSeamSequence
    [LindelofSpace M] [LindelofSpace N] [IsManifold IP ∞ M] [IsManifold IP ∞ N]
    [ProperSpace E] {Q : Set E} {cap : E → ℝ} {F : ℕ → M → E} {G : N → E}
    (hfin : ∀ L : ℝ, 0 ≤ L → (Q ∩ closedBall 0 L).Finite)
    (hclosed : IsClosed Q) (hcap : ∀ q ∈ Q, 0 < cap q)
    (hF : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (F j)) (hproper : ∀ j, IsProperMap (F j))
    (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (H : ℕ → ℕ → Set E → ℝ → ℝ → ℝ → Finset ι → (ι → E) → (ι → ℝ) → Prop)
    (hseams : ∀ n A a b δ, ExcisedSliceBuffer Q cap A a b δ →
      ∃ᶠ i in atTop, ∃ t c s, H n i A a b δ t c s ∧
        (∀ k ∈ t, 0 ≤ s k) ∧ ∑ k ∈ t, 2 * s k < min (b - a) (δ / 2)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ R r P, IsExcisedMaterialSequence Q cap (F ∘ j) G R r P ∧
      ∀ n, ∃ A a b δ t c s, ExcisedSliceBuffer Q cap A a b δ ∧ R n ∈ Ioo a b ∧
        (∀ q ∈ Q, r n q ∈ Ioo (δ / 2) δ) ∧ H n (j n) A a b δ t c s ∧
        (∀ k ∈ t, 0 ≤ s k) ∧ (∑ k ∈ t, 2 * s k < min (b - a) (δ / 2)) ∧
        IsRegularSeamFreeSphere (F (j n)) G t c s 0 (R n) ∧
        ∀ q ∈ A, IsRegularSeamFreeSphere (F (j n)) G t c s q (r n q) := by
  obtain ⟨a, b, δ, A, hbuf, hsep, hstep, ha, hδ⟩ := exists_excisedSliceBuffer_sequence hfin hcap
  obtain ⟨j, hj, hdata⟩ := extraction_forall_of_frequently fun n ↦
    hseams n (A n) (a n) (b n) (δ n) (hbuf n)
  choose t c s hH hs hsum using hdata
  choose R hR r hr hout hin P hK hU using fun n ↦
    (hbuf n).exists_transverse_excisedSlice (hF (j n)) (hproper (j n)) hG
      (t n) (c n) (s n) (hs n) (hsum n)
  obtain ⟨hm, ht, hi, he⟩ := excisedSlice_exhaustion hclosed hsep hstep ha hδ hR hr
  refine ⟨j, hj, R, r, P, ?_, fun n ↦ ⟨A n, a n, b n, δ n, t n, c n, s n, hbuf n,
    hR n, hr n, hH n, hs n, hsum n, hout n, hin n⟩⟩
  refine ⟨hm, ht, fun n ↦ (hbuf n).a_pos.trans (hR n).1,
    fun q hq ↦ ⟨fun n ↦ (half_pos (hbuf n).width_pos).trans (hr n q hq).1, hi q hq⟩,
    he, hK, hU, ?_⟩
  intro n
  refine ⟨a n, b n, δ n, A n, hbuf n, hR n, hr n, ?_⟩
  rintro y ρ (⟨rfl, rfl⟩ | ⟨hy, rfl⟩)
  · exact ⟨(hout n).material, (hout n).limit⟩
  · exact ⟨(hin n y hy).material, (hin n y hy).limit⟩

end LeanGeometry.Ilmanen1995
