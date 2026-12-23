module

import LeanGeometry.Compat.Grassmannian.PaperLib

open LeanGeometry.Compat MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

example : OpenGA.Grassmannian E m ≃ᵢ ↥(projectionGrassmannian E m) :=
  projectionGrassmannianEquiv E m

example (P : OpenGA.Grassmannian E m) :
    (projectionGrassmannianEquiv E m P).val = P.plane.starProjection :=
  val_projectionGrassmannianEquiv P

example (Q : projectionGrassmannian E m) :
    ((projectionGrassmannianEquiv E m).symm Q).plane = LinearMap.range Q.val.toLinearMap :=
  plane_projectionGrassmannianEquiv_symm Q

example (P : OpenGA.Grassmannian E m) :
    IsSelfAdjoint P.projection ∧ IsIdempotentElem P.projection ∧
      LinearMap.trace ℝ E P.projection.toLinearMap = (m : ℝ) :=
  (projectionGrassmannianEquiv E m P).property

example (P : OpenGA.Grassmannian E m) :
    (projectionGrassmannianEquiv E m).symm (projectionGrassmannianEquiv E m P) = P :=
  (projectionGrassmannianEquiv E m).symm_apply_apply P

example (Q : projectionGrassmannian E m) :
    ((projectionGrassmannianEquiv E m).symm Q).projection = Q.val := by
  rw [← val_projectionGrassmannianEquiv, IsometryEquiv.apply_symm_apply]

example (Q : projectionGrassmannian E m) (x : E) :
    x ∈ ((projectionGrassmannianEquiv E m).symm Q).plane ↔ Q.val x = x := by
  let P := (projectionGrassmannianEquiv E m).symm Q
  have he : P.projection = Q.val := by
    rw [← val_projectionGrassmannianEquiv]
    exact congrArg Subtype.val ((projectionGrassmannianEquiv E m).apply_symm_apply Q)
  rw [← he]
  exact (P.projection_eq_self_iff x).symm

example (P Q : OpenGA.Grassmannian E m) :
    dist (projectionGrassmannianEquiv E m P) (projectionGrassmannianEquiv E m Q) =
      ‖P.plane.starProjection - Q.plane.starProjection‖ :=
  ((projectionGrassmannianEquiv E m).dist_eq P Q).trans (P.dist_eq Q)

example : OpenGA.Grassmannian E m ≃ᵐ ↥(projectionGrassmannian E m) :=
  (projectionGrassmannianEquiv E m).toHomeomorph.toMeasurableEquiv

example : Nonempty (OpenGA.Grassmannian E m) ↔ m ≤ Module.finrank ℝ E := by
  constructor
  · rintro ⟨P⟩
    exact le_finrank_of_mem_projectionGrassmannian (projectionGrassmannianEquiv E m P).property
  · intro hm
    obtain ⟨Q, hQ⟩ := nonempty_projectionGrassmannian_iff.mpr hm
    exact ⟨(projectionGrassmannianEquiv E m).symm ⟨Q, hQ⟩⟩

-- A concrete rank-one test. The preimage must be the horizontal axis itself.
example :
    let Q : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨planarHorizontalProj, planarHorizontalProj_mem_projectionGrassmannian⟩
    ((projectionGrassmannianEquiv _ 1).symm Q).plane =
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
  dsimp only
  rw [plane_projectionGrassmannianEquiv_symm]
  exact Submodule.range_starProjection _

#check @projectionGrassmannianEquiv
#check @val_projectionGrassmannianEquiv
#check @plane_projectionGrassmannianEquiv_symm
#print axioms LeanGeometry.Compat.projectionGrassmannianEquiv
#print axioms LeanGeometry.Compat.val_projectionGrassmannianEquiv
#print axioms LeanGeometry.Compat.plane_projectionGrassmannianEquiv_symm

-- Even for ambient dimension twice the rank the inverse cannot return the kernel.
example (Q : projectionGrassmannian E m) (hm : 0 < m) :
    ((projectionGrassmannianEquiv E m).symm Q).plane ≠ LinearMap.ker Q.val.toLinearMap := by
  let P := (projectionGrassmannianEquiv E m).symm Q
  have hne : P.plane ≠ ⊥ := Submodule.one_le_finrank_iff.mp (P.finrank_plane.symm ▸ hm)
  obtain ⟨x, hx, hnx⟩ := P.plane.ne_bot_iff.mp hne
  have he : P.projection = Q.val := by
    rw [← val_projectionGrassmannianEquiv]
    exact congrArg Subtype.val ((projectionGrassmannianEquiv E m).apply_symm_apply Q)
  have hfix : Q.val x = x := he ▸ (P.projection_eq_self_iff x).mpr hx
  intro hk
  have hz : Q.val x = 0 := (LinearMap.mem_ker.mp (hk ▸ hx))
  exact hnx (hfix.symm.trans hz)
