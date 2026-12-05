module

public import LeanGeometry.Ilmanen1995.CrosscutBoundarySpliceComparison
public import LeanGeometry.Ilmanen1995.SlitBoundaryRefinedSplice

/-! # Complement labels for a realized refined splice -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

private theorem cast_component_mk {U V : Set ℂ} (h : U = V) (z : ↥U) :
    cast (congrArg (fun W : Set ℂ ↦ ConnectedComponents ↥W) h) (ConnectedComponents.mk z) =
      ConnectedComponents.mk (⟨z.val,h ▸ z.property⟩ : ↥V) := by
  subst V
  rfl

/-- Suppose the chosen refined splice has been realized on the true
successor boundary. If every retained closed shore has its original
material projection, the natural chart label of each successor cycle
agrees with the actual complementary-component quotient. Bijectivity
therefore propagates to this particular occurrence homeomorphism. -/
public theorem ProperPlanarCrosscut.refinedSplice_complementComponent_bijective
    {M D T : Type*} [TopologicalSpace M] [TopologicalSpace D] [DiscreteTopology D] [Finite D]
    [TopologicalSpace T] [DiscreteTopology T] {A B : Set M}
    (chart : OpenPartialHomeomorph M ℂ)
    (hA : IsOpen A) (hSA : closure A ⊆ chart.source) (hKA : IsCompact (closure A))
    (hB : IsOpen B) (hSB : closure B ⊆ chart.source) (hKB : IsCompact (closure B))
    [Finite (ConnectedComponents ↥(chart '' A)ᶜ)]
    (p : Perm D) (H : SlitBoundaryOccurrence p ≃ₜ ↥(MaterialCutOpen.boundary A))
    (a b : D)
    (cut : ProperPlanarCrosscut (chart '' A)
      (chart (H (slitBoundaryCorner p a)).val.project.val)
      (chart (H (slitBoundaryCorner p b)).val.project.val))
    (hChart : chart '' B = chart '' A \ segment ℝ
      (chart (H (slitBoundaryCorner p a)).val.project.val)
      (chart (H (slitBoundaryCorner p b)).val.project.val))
    (length : Bool → ℕ) (positive : ∀ s, 0 < length s)
    (index : (D ⊕ (Σ s : Bool, Fin (length s))) ≃ T)
    (J : SlitBoundaryOccurrence (index.permCongr (slitBoundaryRefinedSplice p a b length positive))
      ≃ₜ ↥(MaterialCutOpen.boundary B))
    (hKeep : ∀ d, (J (slitBoundaryCorner _ (index (Sum.inl d)))).val.project.val =
      (H (slitBoundaryCorner p d)).val.project.val)
    (hπ : Bijective (slitBoundaryCycleComplementComponent chart hA hSA hKA p H)) :
    Bijective (slitBoundaryCycleComplementComponent chart hB hSB hKB _ J) := by
  let x := chart (H (slitBoundaryCorner p a)).val.project.val
  let y := chart (H (slitBoundaryCorner p b)).val.project.val
  let W := chart '' A \ segment ℝ x y
  let q := slitBoundaryRefinedSplice p a b length positive
  let next := index.permCongr q
  let coarse := slitBoundaryCycleSplice p a b
  let π := slitBoundaryCycleComplementComponent chart hA hSA hKA p H
  let ψ := slitBoundaryCycleComplementComponent chart hB hSB hKB next J
  let shift := complementComponentAfterCrosscut (chart '' A) x y
  obtain ⟨hab,σ,hσ,hOnto,hOne⟩ := cut.exists_chart_boundary_splice_complement_labels
    chart hA hSA hKA p H a b
  let fold := (permCongr_orbitEquiv index q).symm.trans
    (slitBoundaryRefinedSplice_orbitEquiv p a b length positive)
  have hFold (z : D ⊕ (Σ s : Bool, Fin (length s))) :
      fold (edgeSideOrbitOf next (index z)) =
        edgeSideOrbitOf coarse (slitBoundarySpliceContract length z) := by
    simp only [fold, Equiv.trans_apply, next, permCongr_orbitEquiv_symm_apply,
      index.symm_apply_apply, slitBoundaryRefinedSplice_orbitEquiv_apply, coarse, q]
  have hEq : (chart '' B)ᶜ = Wᶜ :=
    congrArg Set.compl hChart
  let castLabel := Equiv.cast (congrArg (fun A : Set ℂ ↦ ConnectedComponents ↥A) hEq)
  have hOld (d : D) :
      castLabel (ψ (edgeSideOrbitOf next (index (Sum.inl d)))) =
        σ (fold (edgeSideOrbitOf next (index (Sum.inl d)))) := by
    let oldPoint := MaterialCutOpen.chartBoundaryComplementPoint chart hA hSA hKA (H (slitBoundaryCorner p d))
    let newPoint := MaterialCutOpen.chartBoundaryComplementPoint chart hB hSB hKB
      (J (slitBoundaryCorner next (index (Sum.inl d))))
    have hOldPoint : π (edgeSideOrbitOf p d) = ConnectedComponents.mk oldPoint := rfl
    have hNewPoint : ψ (edgeSideOrbitOf next (index (Sum.inl d))) =
        ConnectedComponents.mk newPoint := rfl
    have hKeepPoint : newPoint.val = oldPoint.val :=
      congrArg chart (hKeep d)
    have hRight : σ (fold (edgeSideOrbitOf next (index (Sum.inl d)))) =
        shift (ConnectedComponents.mk oldPoint) := by
      rw [hFold]
      exact (hσ (Sum.inl d)).trans (congrArg shift hOldPoint)
    rw [hRight,hNewPoint]
    change _ = complementComponentAfterCrosscut (chart '' A) x y (ConnectedComponents.mk oldPoint)
    rw [complementComponentAfterCrosscut_mk]
    exact (cast_component_mk hEq newPoint).trans (congrArg ConnectedComponents.mk (Subtype.ext hKeepPoint))
  have hRep (z : EdgeSideOrbit next) : ∃ d, z = edgeSideOrbitOf next (index (Sum.inl d)) := by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep z
    obtain ⟨v,rfl⟩ := index.surjective u
    cases v with
    | inl d => exact ⟨d,rfl⟩
    | inr s =>
      refine ⟨a,fold.injective ?_⟩
      change fold (edgeSideOrbitOf next (index (Sum.inr s))) =
        fold (edgeSideOrbitOf next (index (Sum.inl a)))
      rw [hFold,hFold]
      exact Quotient.sound ((slitBoundaryCycleSplice_sameCycle_iff p hab _ _).mpr (Or.inl
        (Equiv.Perm.SameCycle.refl p a)))
  have hMaps : castLabel ∘ ψ = σ ∘ fold := by
    funext z
    obtain ⟨d,rfl⟩ := hRep z
    exact hOld d
  have hBij : Bijective (castLabel ∘ ψ) := by
    rw [hMaps]
    exact (show Bijective σ from ⟨hOne hπ.1,hOnto hπ.2⟩).comp fold.bijective
  exact ⟨fun _ _ h ↦ hBij.1 (congrArg castLabel h),
    fun c ↦ by
      obtain ⟨z,hz⟩ := hBij.2 (castLabel c)
      exact ⟨z,castLabel.injective hz⟩⟩

end LeanGeometry.Ilmanen1995
