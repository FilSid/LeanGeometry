module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Disjoint

/-! # Pulling a disjoint partition back through local coordinates -/

namespace LeanGeometry

open Set Function

/-- If the inverse coordinate maps send the pieces to disjoint sets covering
`π '' Z`, the corresponding coordinate preimages partition `Z`. -/
public theorem disjoint_partition_of_inv_image {X Q V : Type*}
    {π : X → Q} {Z : Set X} {D : Set Q} {U : ℕ → Set Q} {W T : ℕ → Set V}
    {L : ℕ → Q → V} {ι : ℕ → V → Q}
    (hπ : MapsTo π Z D) (hb : ∀ i, BijOn (L i) (D ∩ U i) (W i))
    (hi : ∀ i, LeftInvOn (ι i) (L i) (D ∩ U i)) (hs : ∀ i, T i ⊆ W i)
    (hd : Pairwise (Disjoint on fun i ↦ ι i '' T i)) (hc : π '' Z ⊆ ⋃ i, ι i '' T i) :
    let A := fun i ↦ (Z ∩ π ⁻¹' U i) ∩ (L i ∘ π) ⁻¹' T i
    Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Z := by
  intro A
  have hm (i : ℕ) : MapsTo π (A i) (ι i '' T i) :=
    fun _ hx ↦ ⟨_, hx.2, hi i ⟨hπ hx.1.1, hx.1.2⟩⟩
  refine ⟨?_, Subset.antisymm (iUnion_subset fun _ _ h ↦ h.1.1) ?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp (hd hij) (hm i hx) (hm j hy)
  · intro x hx
    obtain ⟨i, w, hw, he⟩ := mem_iUnion.mp (hc (mem_image_of_mem _ hx))
    obtain ⟨q, hq, rfl⟩ := (hb i).surjOn (hs i hw)
    rw [hi i hq] at he
    subst q
    exact mem_iUnion.mpr ⟨i, ⟨hx, hq.2⟩, hw⟩

end LeanGeometry
