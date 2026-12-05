module

public import LeanGeometry.Ilmanen1995.CutOpenBoundaryComplement

/-! # The natural complement labels of an actual boundary are intrinsic -/

namespace LeanGeometry.Ilmanen1995

open Function Set

private theorem boundaryCycle_eq_of_homeomorph
    {D T : Type*} [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace T] [DiscreteTopology T]
    {p : Equiv.Perm D} {q : Equiv.Perm T}
    (H : SlitBoundaryOccurrence p ≃ₜ SlitBoundaryOccurrence q) {u v : SlitBoundaryOccurrence p}
    (h : slitBoundaryCycle p u = slitBoundaryCycle p v) :
    slitBoundaryCycle q (H u) = slitBoundaryCycle q (H v) := by
  have hu : u ∈ connectedComponent v := (slitBoundary_connectedComponent_eq_cycle_fiber p v).symm ▸ h
  have hHu : H u ∈ connectedComponent (H v) := H.continuous.mapsTo_connectedComponent v hu
  rw [slitBoundary_connectedComponent_eq_cycle_fiber] at hHu
  exact hHu

/-- A homeomorphism of two boundary occurrences identifies their cycle
labels, independently of the orientations and enumerations used. -/
public theorem exists_boundaryCycleEquiv_of_homeomorph
    {D T : Type*} [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace T] [DiscreteTopology T]
    (p : Equiv.Perm D) (q : Equiv.Perm T)
    (H : SlitBoundaryOccurrence p ≃ₜ SlitBoundaryOccurrence q) :
    ∃ e : EdgeSideOrbit p ≃ EdgeSideOrbit q,
      ∀ z, e (slitBoundaryCycle p z) = slitBoundaryCycle q (H z) := by
  let label : EdgeSideOrbit p → EdgeSideOrbit q :=
    Quotient.lift (fun d ↦ slitBoundaryCycle q (H (slitBoundaryCorner p d)))
      (fun d e h ↦ boundaryCycle_eq_of_homeomorph H
        (show slitBoundaryCycle p (slitBoundaryCorner p d) =
          slitBoundaryCycle p (slitBoundaryCorner p e) from Quotient.sound h))
  have hRead (z : SlitBoundaryOccurrence p) :
      label (slitBoundaryCycle p z) = slitBoundaryCycle q (H z) := by
    obtain ⟨⟨d,t⟩,rfl⟩ := Quotient.exists_rep z
    change slitBoundaryCycle q (H (slitBoundaryCorner p d)) =
      slitBoundaryCycle q (H (slitBoundaryPoint p d t))
    apply boundaryCycle_eq_of_homeomorph H
    rfl
  have hi : Injective label := by
    intro a b h
    obtain ⟨d,rfl⟩ := Quotient.exists_rep a
    obtain ⟨e,rfl⟩ := Quotient.exists_rep b
    change slitBoundaryCycle q (H (slitBoundaryCorner p d)) =
      slitBoundaryCycle q (H (slitBoundaryCorner p e)) at h
    have h' := boundaryCycle_eq_of_homeomorph H.symm h
    rw [H.symm_apply_apply,H.symm_apply_apply] at h'
    exact h'
  have hs : Surjective label := by
    intro a
    obtain ⟨t,rfl⟩ := Quotient.exists_rep a
    refine ⟨slitBoundaryCycle p (H.symm (slitBoundaryCorner q t)),?_⟩
    rw [hRead,H.apply_symm_apply]
    rfl
  exact ⟨Equiv.ofBijective label ⟨hi,hs⟩,hRead⟩

/-- The complement-label map of the same cut-open face has the same
bijectivity for every actual occurrence presentation. This applies in
particular when the splice chooses to reverse an entire old cycle. -/
public theorem boundaryCycleComplementComponent_bijective_iff
    {M D T : Type*} [TopologicalSpace M] [TopologicalSpace D] [DiscreteTopology D]
    [TopologicalSpace T] [DiscreteTopology T] {A : Set M}
    (chart : OpenPartialHomeomorph M ℂ)
    (hA : IsOpen A) (hS : closure A ⊆ chart.source) (hK : IsCompact (closure A))
    (p : Equiv.Perm D) (q : Equiv.Perm T)
    (H : SlitBoundaryOccurrence p ≃ₜ ↥(MaterialCutOpen.boundary A))
    (J : SlitBoundaryOccurrence q ≃ₜ ↥(MaterialCutOpen.boundary A)) :
    Bijective (slitBoundaryCycleComplementComponent chart hA hS hK p H) ↔
      Bijective (slitBoundaryCycleComplementComponent chart hA hS hK q J) := by
  let F := H.trans J.symm
  obtain ⟨e,he⟩ := exists_boundaryCycleEquiv_of_homeomorph p q F
  let π := slitBoundaryCycleComplementComponent chart hA hS hK p H
  let ψ := slitBoundaryCycleComplementComponent chart hA hS hK q J
  have hMaps : π = ψ ∘ e := by
    funext u
    obtain ⟨d,rfl⟩ := Quotient.exists_rep u
    change π (slitBoundaryCycle p (slitBoundaryCorner p d)) =
      ψ (e (slitBoundaryCycle p (slitBoundaryCorner p d)))
    rw [he]
    have hJ : J (F (slitBoundaryCorner p d)) = H (slitBoundaryCorner p d) := J.apply_symm_apply _
    dsimp only [π,ψ]
    rw [slitBoundaryCycleComplementComponent_apply,slitBoundaryCycleComplementComponent_apply,
      Function.comp_apply,Function.comp_apply,hJ]
  rw [show slitBoundaryCycleComplementComponent chart hA hS hK p H = _ from hMaps]
  constructor
  · intro h
    have hId : ψ = (ψ ∘ e) ∘ e.symm := by funext u; simp
    rw [show slitBoundaryCycleComplementComponent chart hA hS hK q J = _ from hId]
    exact h.comp e.symm.bijective
  · exact fun h ↦ h.comp e.bijective

end LeanGeometry.Ilmanen1995
