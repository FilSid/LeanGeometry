module

public import LeanGeometry.Ilmanen1995.SlitBoundaryNormalizedPhase
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.DimOne

/-! # Regular extensions of the normalized actual closed edge phases -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology
open scoped ContDiff unitInterval

/-- A regular extension at every point of the closed interval is (C^2)
on one open neighborhood of the interval. The ordinary derivative
agrees with the within derivative at the closed endpoints as well. -/
public theorem exists_open_regular_closed_phase {g : ℝ → ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g t ∧ deriv g t ≠ 0) :
    ∃ W : Set ℝ, IsOpen W ∧ Icc (0 : ℝ) 1 ⊆ W ∧ ContDiffOn ℝ 2 g W ∧
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin g (Icc 0 1) t ≠ 0 := by
  classical
  have hLoc (t : ↥(Icc (0 : ℝ) 1)) : ∃ W : Set ℝ, IsOpen W ∧ t.val ∈ W ∧ ContDiffOn ℝ 2 g W := by
    obtain ⟨s,hs,hg⟩ := (h t t.property).1.contDiffOn le_rfl (by norm_num)
    exact ⟨interior s,isOpen_interior,mem_interior_iff_mem_nhds.mpr hs,hg.mono interior_subset⟩
  choose W hO hm hc using hLoc
  have hAll : IsOpen (⋃ t, W t) := isOpen_iUnion hO
  refine ⟨⋃ t, W t,hAll,fun t ht ↦ mem_iUnion.mpr ⟨⟨t,ht⟩,hm ⟨t,ht⟩⟩,?_,?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨W i,hO i,hi,(hc i).mono inter_subset_right⟩
  · intro x hx
    have hd := (h x hx).1.differentiableAt (by norm_num)
    rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
    exact (h x hx).2

/-- The normalization of a single actual occurrence cycle preserves the
original closed interval parameter and hence the regular material
extension of every directed edge. -/
public theorem exists_normalized_regular_closed_material_phase
    {B J : Type*} [TopologicalSpace B] [TopologicalSpace J] [DiscreteTopology J] [Finite J]
    (next : Equiv.Perm J) (H : SlitBoundaryOccurrence next ≃ₜ B)
    (hOne : Nat.card (EdgeSideOrbit next) = 1) (p : B → ℂ)
    (hEdges : ∀ j : J, ∃ γ : ℝ → ℂ,
      (∀ t : I, γ t.val = p (H (slitBoundaryPoint next j t))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0) :
    ∃ (n : ℕ), 0 < n ∧ ∃ index : Fin n ≃ J,
      ∃ phase : AddCircle (1 : ℝ) ≃ₜ B,
        (∀ i, index (finRotate n i) = next (index i)) ∧
        (∀ i (t : I), phase ((((i.val : ℝ)+t.val)/(n : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
          H (slitBoundaryPoint next (index i) t)) ∧
        ∃ (γ : Fin n → ℝ → ℂ) (W : Fin n → Set ℝ),
          (∀ i, IsOpen (W i)) ∧ (∀ i, Icc (0 : ℝ) 1 ⊆ W i) ∧
          (∀ i, ContDiffOn ℝ 2 (γ i) (W i)) ∧
          (∀ i x, x ∈ Icc (0 : ℝ) 1 → derivWithin (γ i) (Icc 0 1) x ≠ 0) ∧
          ∀ i (t : I), γ i t.val =
            p (phase ((((i.val : ℝ)+t.val)/(n : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
  classical
  obtain ⟨n,hn,index,P,hNext,hPhase⟩ := exists_normalized_singleBoundary_phase next hOne
  let phase := P.trans H
  have hRead (i : Fin n) (t : I) :
      phase ((((i.val : ℝ)+t.val)/(n : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        H (slitBoundaryPoint next (index i) t) := congrArg H (hPhase i t)
  choose γ hγ hReg using fun i : Fin n ↦ hEdges (index i)
  choose W hO hIncl hC hD using fun i : Fin n ↦ exists_open_regular_closed_phase (hReg i)
  exact ⟨n,hn,index,phase,hNext,hRead,γ,W,hO,hIncl,hC,hD,
    fun i t ↦ (hγ i t).trans (congrArg p (hRead i t).symm)⟩

end LeanGeometry.Ilmanen1995
