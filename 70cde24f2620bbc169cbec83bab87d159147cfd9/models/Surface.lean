module

import LeanGeometry.Compat.Grassmannian.Surface

open LeanGeometry.Compat LeanGeometry.Ilmanen1995

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

example : OpenGA.Grassmannian E 2 ≃ᵢ SurfacePlane E :=
  surfacePlaneEquiv E

example (P : OpenGA.Grassmannian E 2) :
    (surfacePlaneEquiv E P).val = P.plane.starProjection :=
  val_surfacePlaneEquiv P

example (Q : SurfacePlane E) :
    ((surfacePlaneEquiv E).symm Q).plane = LinearMap.range Q.val.toLinearMap :=
  plane_surfacePlaneEquiv_symm Q

example (P : OpenGA.Grassmannian E 2) :
    (surfacePlaneEquiv E).symm (surfacePlaneEquiv E P) = P :=
  (surfacePlaneEquiv E).symm_apply_apply P

example (Q : SurfacePlane E) :
    ((surfacePlaneEquiv E).symm Q).projection = Q.val := by
  rw [← val_surfacePlaneEquiv, IsometryEquiv.apply_symm_apply]

example (Q : SurfacePlane E) (x : E) :
    x ∈ ((surfacePlaneEquiv E).symm Q).plane ↔ Q.val x = x := by
  let P := (surfacePlaneEquiv E).symm Q
  have he : P.projection = Q.val := by
    rw [← val_surfacePlaneEquiv]
    exact congrArg Subtype.val ((surfacePlaneEquiv E).apply_symm_apply Q)
  rw [← he]
  exact (P.projection_eq_self_iff x).symm

example (P Q : OpenGA.Grassmannian E 2) :
    dist (surfacePlaneEquiv E P) (surfacePlaneEquiv E Q) =
      ‖P.plane.starProjection - Q.plane.starProjection‖ :=
  ((surfacePlaneEquiv E).dist_eq P Q).trans (P.dist_eq Q)

example : OpenGA.Grassmannian E 2 ≃ᵐ SurfacePlane E :=
  (surfacePlaneEquiv E).toHomeomorph.toMeasurableEquiv

-- In dimension four this rules out an orthocomplement masquerading as an isometry.
example (W : Submodule ℝ E) (hW : Module.finrank ℝ W = 2) :
    ((surfacePlaneEquiv E).symm (SurfacePlane.ofSubmodule W hW)).plane = W := by
  rw [plane_surfacePlaneEquiv_symm]
  exact Submodule.range_starProjection W

example : Nonempty (SurfacePlane E) ↔ 2 ≤ Module.finrank ℝ E := by
  constructor
  · rintro ⟨Q⟩
    let P := (surfacePlaneEquiv E).symm Q
    exact P.finrank_plane ▸ (Submodule.finrank_le P.plane)
  · intro hd
    let v : Fin 2 → E := fun i ↦ stdOrthonormalBasis ℝ E (Fin.castLE hd i)
    have hv : LinearIndependent ℝ v :=
      (stdOrthonormalBasis ℝ E).toBasis.linearIndependent.comp _ (Fin.castLE_injective hd)
    exact ⟨surfacePlaneEquiv E ⟨Submodule.span ℝ (Set.range v), by
      rw [finrank_span_eq_card hv, Fintype.card_fin]⟩⟩

#check @surfacePlaneEquiv
#check @val_surfacePlaneEquiv
#check @plane_surfacePlaneEquiv_symm
#print axioms LeanGeometry.Compat.surfacePlaneEquiv
#print axioms LeanGeometry.Compat.val_surfacePlaneEquiv
#print axioms LeanGeometry.Compat.plane_surfacePlaneEquiv_symm

example (Q : SurfacePlane E) :
    ((surfacePlaneEquiv E).symm Q).plane ≠ LinearMap.ker Q.val.toLinearMap := by
  let P := (surfacePlaneEquiv E).symm Q
  have hne : P.plane ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by rw [P.finrank_plane]; decide)
  obtain ⟨x, hx, hnx⟩ := P.plane.ne_bot_iff.mp hne
  have he : P.projection = Q.val := by
    rw [← val_surfacePlaneEquiv]
    exact congrArg Subtype.val ((surfacePlaneEquiv E).apply_symm_apply Q)
  have hfix : Q.val x = x := he ▸ (P.projection_eq_self_iff x).mpr hx
  intro hk
  have hz : Q.val x = 0 := (LinearMap.mem_ker.mp (hk ▸ hx))
  exact hnx (hfix.symm.trans hz)
