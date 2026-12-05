module

public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
public import LeanGeometry.Ilmanen1995.ClosedPieceHomeomorph

/-! # Intrinsic Euler characteristic of the actual polygonal core -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology
open scoped unitInterval

/-- A compact core with a genuine attached cylinder retracts onto that
core. The annulus is embedded and meets the core exactly along its bottom
section, and the retraction sends each height back to the same phase. -/
public theorem exists_homotopyEquiv_attached_annulus_core
    {B X : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X]
    (D : Set X) (hD : IsCompact D) (c : B × I → X) (hc : IsClosedEmbedding c)
    (hMeet : D ∩ range c = range (fun b ↦ c (b,0))) :
    ∃ H : ContinuousMap.HomotopyEquiv D ↥(D ∪ range c),
      (∀ x, (H x).val = x.val) ∧
      ∀ b t, (H.invFun ⟨c (b,t),Or.inr (mem_range_self (b,t))⟩).val = c (b,0) := by
  let F := range (fun b ↦ c (b,0))
  have hF : IsCompact F := isCompact_range (hc.continuous.comp (continuous_id.prodMk continuous_const))
  have hFD : F ⊆ D := by
    rw [show F = D ∩ range c from hMeet.symm]
    exact inter_subset_left
  let D₀ := D ×ˢ ({0} : Set I)
  let C := F ×ˢ (univ : Set I)
  let Z := D₀ ∪ C
  let core : D₀ ≃ₜ D :=
    { toFun := fun z ↦ ⟨z.val.1,z.property.1⟩
      invFun := fun x ↦ ⟨(x.val,0),x.property,rfl⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext rfl
        (show z.val.2 = 0 from z.property.2).symm)
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
  have hBottom : IsClosedEmbedding (fun b ↦ c (b,0)) :=
    (hc.continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
      (fun b d h ↦ congrArg Prod.fst (hc.injective h))
  let bottom : B ≃ₜ F := hBottom.isEmbedding.toHomeomorph
  let normal : C ≃ₜ B × I :=
    { toFun := fun z ↦ (bottom.symm ⟨z.val.1,z.property.1⟩,z.val.2)
      invFun := fun z ↦ ⟨((bottom z.1).val,z.2),(bottom z.1).property,mem_univ _⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext
        (congrArg Subtype.val (bottom.apply_symm_apply ⟨z.val.1,z.property.1⟩)) rfl)
      right_inv := fun z ↦ Prod.ext (bottom.symm_apply_apply z.1) rfl
      continuous_toFun := (bottom.symm.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := (((continuous_subtype_val.comp bottom.continuous).comp
        continuous_fst).prodMk continuous_snd).subtype_mk _ }
  let annulus : C ≃ₜ range c := normal.trans hc.isEmbedding.toHomeomorph
  have hBase (w : C) (hw : w.val.2 = 0) : (annulus w).val = w.val.1 := by
    change c (bottom.symm ⟨w.val.1,w.property.1⟩,w.val.2) = w.val.1
    rw [hw]
    exact congrArg Subtype.val (bottom.apply_symm_apply ⟨w.val.1,w.property.1⟩)
  have hZ : IsCompact Z := (hD.prod isCompact_singleton).union (hF.prod isCompact_univ)
  obtain ⟨E,hED,hEC⟩ := exists_homeomorph_union_of_closed_pieces
    (hD.isClosed.prod isClosed_singleton) (hF.isClosed.prod isClosed_univ) hZ core annulus
    (fun z h₁ h₂ ↦ (hBase ⟨z,h₂⟩ h₁.2).symm)
    (fun z hz ↦ by
      have hzF : z.val.1 ∈ F := by
        change z.val.1 ∈ range (fun b ↦ c (b,0))
        rw [← hMeet]
        exact ⟨z.property.1,hz⟩
      exact ⟨hzF,mem_univ _⟩)
  have hZD (z : Z) : z.val.1 ∈ D := z.property.elim (fun h ↦ h.1) (fun h ↦ hFD h.1)
  let read : C(Z,D) :=
    ⟨fun z ↦ ⟨z.val.1,hZD z⟩,(continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let incl : C(D,Z) :=
    ⟨fun x ↦ ⟨(x.val,0),Or.inl ⟨x.property,rfl⟩⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  have hRead : read.comp incl = ContinuousMap.id D := by ext; rfl
  let step (w : I × Z) : I := ⟨w.1.val*w.2.val.2.val,
    mul_nonneg w.1.property.1 w.2.val.2.property.1,
    (mul_le_mul_of_nonneg_right w.1.property.2 w.2.val.2.property.1).trans
      (by simpa only [one_mul] using w.2.val.2.property.2)⟩
  let H (w : I × Z) : X × I := (w.2.val.1,step w)
  have hHC : Continuous H :=
    ((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
      (((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).comp
          continuous_snd)).subtype_mk _)
  have hH (w : I × Z) : H w ∈ Z := by
    rcases w.2.property with hz|hz
    · refine Or.inl ⟨hz.1,Subtype.ext ?_⟩
      change w.1.val * w.2.val.2.val = 0
      rw [show w.2.val.2 = 0 from hz.2]
      exact mul_zero _
    · exact Or.inr ⟨hz.1,mem_univ _⟩
  let P : ContinuousMap.HomotopyEquiv D Z :=
    { toFun := incl
      invFun := read
      left_inv := by rw [hRead]
      right_inv := ⟨{
        toFun := fun w ↦ ⟨H w,hH w⟩
        continuous_toFun := hHC.subtype_mk _
        map_zero_left := fun z ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (zero_mul _)))
        map_one_left := fun z ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (one_mul _))) }⟩ }
  refine ⟨P.trans E.toHomotopyEquiv,fun x ↦ hED (core.symm x),?_⟩
  intro b t
  let w := normal.symm (b,t)
  have hEw : E ⟨w.val,Or.inr w.property⟩ =
      ⟨c (b,t),Or.inr (mem_range_self (b,t))⟩ := by
    apply Subtype.ext
    rw [hEC w]
    change c (normal (normal.symm (b,t))) = _
    rw [normal.apply_symm_apply]
  have he : E.symm ⟨c (b,t),Or.inr (mem_range_self (b,t))⟩ = ⟨w.val,Or.inr w.property⟩ :=
    (congrArg E.symm hEw).symm.trans (E.symm_apply_apply _)
  change (E.symm ⟨c (b,t),Or.inr (mem_range_self (b,t))⟩).val.1 = _
  rw [he]
  rfl

end LeanGeometry.Ilmanen1995
