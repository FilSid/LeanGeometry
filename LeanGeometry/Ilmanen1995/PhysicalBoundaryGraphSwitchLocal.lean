module

public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraphSwitch

/-! # Restricting a physical graph switch to a smaller centered interval -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology

variable {X : Type*} [TopologicalSpace X] {p : X → ℂ} {V : Set X} {x : X}

private theorem PhysicalBoundaryGraph.exists_restrict_centeredBand
    (G : PhysicalBoundaryGraph p V x) {d : ℝ} (hd : 0 < d) (hdG : d ≤ G.r) :
    ∃ B : PhysicalBoundaryGraph p V x,
      B.r = d ∧ B.height = G.height ∧ B.linear = G.linear ∧ B.patch ⊆ G.patch := by
  let J := Ioo (-d) d
  have hJ0 : (0 : ℝ) ∈ J := ⟨neg_neg_of_pos hd,hd⟩
  have hJG : J ⊆ Ioo (-G.r) G.r :=
    fun _ h ↦ ⟨(neg_le_neg hdG).trans_lt h.1,h.2.trans_le hdG⟩
  let W := G.window ∩ Prod.fst ⁻¹' J
  have hW : IsOpen W := G.window_open.inter (isOpen_Ioo.preimage continuous_fst)
  have hW0 : (0 : ℝ × ℝ) ∈ W := ⟨G.window_zero,hJ0⟩
  let Old := ↥(G.window ∩ {q : ℝ × ℝ | G.height q.1 ≤ q.2})
  let New := ↥(W ∩ {q : ℝ × ℝ | G.height q.1 ≤ q.2})
  let R : Set Old := {z | z.val.1 ∈ J}
  have hR : IsOpen R := isOpen_Ioo.preimage continuous_subtype_val.fst
  let toOld (q : New) : Old := ⟨q.val,q.property.1.1,q.property.2⟩
  have hRto (q : New) : toOld q ∈ R := q.property.1.2
  let back (q : R) : New :=
    ⟨q.val.val,⟨q.val.property.1,q.property⟩,q.val.property.2⟩
  have hToC : Continuous toOld :=
    continuous_subtype_val.subtype_mk (fun q ↦ (toOld q).property)
  have hBackC : Continuous back :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun q ↦ (back q).property)
  let H₀ : New ≃ₜ R :=
    { toFun := fun q ↦ ⟨toOld q,hRto q⟩
      invFun := back
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := hToC.subtype_mk hRto
      continuous_invFun := hBackC }
  let f : New → X := fun q ↦ (G.coord (toOld q)).val
  have hf : IsOpenEmbedding f :=
    G.patch_open.isOpenEmbedding_subtypeVal.comp (G.coord.isOpenEmbedding.comp
      (hR.isOpenEmbedding_subtypeVal.comp H₀.isOpenEmbedding))
  obtain ⟨L,hL⟩ := G.height_lipschitz
  let B : PhysicalBoundaryGraph p V x :=
    { linear := G.linear
      r := d
      r_pos := hd
      height := G.height
      height_zero := G.height_zero
      height_lipschitz := ⟨L,hL.mono hJG⟩
      window := W
      window_open := hW
      window_zero := hW0
      window_x := inter_subset_right
      patch := range f
      patch_open := hf.isOpen_range
      coord := hf.isEmbedding.toHomeomorph
      coord_zero := G.coord_zero
      read := fun q ↦ G.read (toOld q)
      side := fun q ↦ G.side (toOld q) }
  refine ⟨B,rfl,rfl,rfl,?_⟩
  rintro _ ⟨z,rfl⟩
  exact (G.coord (toOld z)).property

/-- A uniformly positive projected secant slope on a smaller centered
interval suffices to change the physical vertical direction. The same
boundary visit is retained in an open subpatch of the original graph. -/
public theorem PhysicalBoundaryGraph.exists_regraph_at_vertical_on
    (G : PhysicalBoundaryGraph p V x) {d a b η : ℝ} (hd : 0 < d) (hdG : d < G.r)
    (hη : 0 < η)
    (hMargin : ∀ ⦃u v⦄, u ∈ Ioo (-d) d → v ∈ Ioo (-d) d → u < v →
      η*(v-u) ≤ b*(v-u)-a*(G.height v-G.height u)) :
    ∃ H : PhysicalBoundaryGraph p V x,
      H.patch ⊆ G.patch ∧ H.linear (0,1) = G.linear (a,b) ∧
      ∀ w, H.linear (graphSwitchCoordinates a b w) = G.linear w := by
  obtain ⟨B,hr,hheight,hlinear,hpatch⟩ := G.exists_restrict_centeredBand hd hdG.le
  have hB : ∀ ⦃u v⦄, u ∈ Ioo (-B.r) B.r → v ∈ Ioo (-B.r) B.r → u < v →
      η*(v-u) ≤ b*(v-u)-a*(B.height v-B.height u) := by
    rw [hr,hheight]
    exact hMargin
  obtain ⟨H,hs,hvert,hread⟩ := B.exists_regraph_at_vertical hη hB
  rw [hlinear] at hvert hread
  exact ⟨H,hs.trans hpatch,hvert,hread⟩

end LeanGeometry.Ilmanen1995
