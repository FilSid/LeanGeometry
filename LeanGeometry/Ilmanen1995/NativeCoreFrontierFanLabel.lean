module

public import LeanGeometry.Ilmanen1995.NativeCoreFrontierFanPath

/-! # The native side equivalence chooses the same lifted frontier child -/

namespace LeanGeometry.Ilmanen1995.NativeCoreMarkedSubdivision

open Geometry
local notation "Plane" => ℝ × ℝ

variable {J : SimplicialComplex ℝ Plane}
  {side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J}
  {a b : MeshFrontierEdge J → Plane} {marks : Set Plane}
  (B : NativeCoreMarkedSubdivision J side a b marks)

/-- The boundary child used in the material seam is the same child
identified by the native side equivalence and Euler labels. -/
public theorem frontierFanChild_eq_coreFanOuterSidesEquiv_symm
    (g : coreFanCollarChordIndex J B.count) :
    B.frontierFanChild g =
      (coreFanOuterSidesEquiv J side B.count B.reverseBoundary).symm (.inr g) := by
  apply (coreFanOuterSidesEquiv J side B.count B.reverseBoundary).injective
  rw [Equiv.apply_symm_apply]
  rcases g with ⟨g,j⟩
  let s := side.symm (.inr g)
  have hSide : side s = .inr g := side.apply_symm_apply (.inr g)
  let β (s : (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J) :=
    Fin (B.count (meshCoreSideEdge J s))
  let l : β (.inr g) := if B.reverseBoundary g then j.rev else j
  have hCount : B.count (.inr g) = B.count (meshCoreSideEdge J (side s)) := by
    rw [hSide]
    rfl
  have hFirst : (Equiv.sigmaCongrLeft side) (⟨s,Fin.cast hCount l⟩ : Σ q, β (side q)) =
      (⟨.inr g,l⟩ : Σ q, β q) := by
    refine Sigma.ext hSide ?_
    exact (Fin.heq_ext_iff (congrArg (fun q ↦ B.count (meshCoreSideEdge J q)) hSide)).mpr rfl
  let order (s : (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J) : Equiv.Perm (β s) :=
    match s with
    | .inl (_,j) => if j = 0 then Equiv.refl _ else Fin.revPerm
    | .inr i => if B.reverseBoundary i then Fin.revPerm else Equiv.refl _
  let step₂ : (Σ p : MeshInteriorEdge J × Fin 2, β (.inl p)) ≃
      (Σ i : MeshInteriorEdge J, Fin (B.count (.inl i))) × Fin 2 :=
    ⟨fun ⟨⟨i,s⟩,j⟩ ↦ (⟨i,j⟩,s),fun ⟨⟨i,j⟩,s⟩ ↦ ⟨(i,s),j⟩,
      fun ⟨_,_,_⟩ ↦ rfl,fun ⟨_,_,_⟩ ↦ rfl⟩
  let H := (Equiv.sigmaCongrRight order).trans
    ((Equiv.sumSigmaDistrib β).trans (Equiv.sumCongr step₂ (Equiv.refl _)))
  change H ((Equiv.sigmaCongrLeft side) (⟨s,Fin.cast hCount l⟩ : Σ q, β (side q))) = _
  rw [hFirst]
  change Sum.inr (⟨g,(if B.reverseBoundary g then Fin.revPerm else Equiv.refl _) l⟩ :
    coreFanCollarChordIndex J B.count) = Sum.inr ⟨g,j⟩
  cases hb : B.reverseBoundary g <;> simp [l,hb]

end LeanGeometry.Ilmanen1995.NativeCoreMarkedSubdivision
