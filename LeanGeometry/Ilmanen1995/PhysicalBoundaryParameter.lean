module

public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraph

/-! # The horizontal parameter of the true boundary visits -/

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Metric Topology
open scoped NNReal

variable {X : Type*} [TopologicalSpace X] {p : X → ℂ} {V : Set X} {x : X}

/-- The horizontal coordinate parametrizes an open set of abstract
boundary visits. Its physical expression uses the same chart as the
closed epigraph, even if other visits share the materials of endpoints. -/
public theorem PhysicalBoundaryGraph.exists_boundaryParameter
    (G : PhysicalBoundaryGraph p V x) (hx : x ∉ V) :
    ∃ (J : Set ℝ) (k : J → ↥Vᶜ),
      IsOpen J ∧ 0 ∈ J ∧ J ⊆ Ioo (-G.r) G.r ∧ IsOpenEmbedding k ∧
      (∀ u, (k u).val ∈ G.patch) ∧
      (∀ u, p (k u).val = p x + G.linear (u.val, G.height u.val)) ∧
      ∀ u, u.val = 0 → k u = ⟨x,hx⟩ := by
  obtain ⟨L,hL⟩ := G.height_lipschitz
  let C := Ioo (-G.r) G.r
  let f (u : ℝ) : ℝ × ℝ := (u,G.height u)
  let J := f ⁻¹' G.window ∩ C
  let P : Set ↥Vᶜ := Subtype.val ⁻¹' G.patch
  have hC : IsOpen C := isOpen_Ioo
  have hF : ContinuousOn f C := continuousOn_id.prodMk hL.continuousOn
  have hJ : IsOpen J := by simpa only [J, inter_comm] using
    hF.isOpen_inter_preimage hC G.window_open
  have hJ₀ : 0 ∈ J := ⟨by change (0,G.height 0) ∈ G.window; rw [G.height_zero]; exact G.window_zero,neg_lt_zero.mpr G.r_pos,G.r_pos⟩
  have hP : IsOpen P := G.patch_open.preimage continuous_subtype_val
  let k (u : J) : P :=
    ⟨⟨(G.coord ⟨f u.val,u.property.1,by change G.height u.val ≤ G.height u.val; rfl⟩).val,
      fun hu ↦ (lt_irrefl _) ((G.side _).1 hu)⟩,(G.coord _).property⟩
  let coordIn (z : P) := G.coord.symm ⟨z.val.val,z.property⟩
  have hAt (z : P) : (coordIn z).val.2 = G.height (coordIn z).val.1 := by
    have hq : (G.coord (coordIn z)).val = z.val.val :=
      congrArg Subtype.val (G.coord.apply_symm_apply _)
    refine le_antisymm (le_of_not_gt ?_) (coordIn z).property.2
    intro hs
    exact z.val.property (hq ▸ (G.side (coordIn z)).2 hs)
  let kinv (z : P) : J :=
    ⟨(coordIn z).val.1,by
      refine ⟨?_, G.window_x (coordIn z).property.1⟩
      change ((coordIn z).val.1,G.height (coordIn z).val.1) ∈ G.window
      rw [← hAt z, Prod.mk.eta]
      exact (coordIn z).property.1⟩
  have hKCoord : Continuous (fun u : J ↦ (⟨f u.val,u.property.1,
      by change G.height u.val ≤ G.height u.val; rfl⟩ :
        ↥(G.window ∩ {w : ℝ × ℝ | G.height w.1 ≤ w.2}))) :=
    (hF.mono (show J ⊆ C from fun _ j ↦ j.2)).domRestrict.subtype_mk _
  let h : J ≃ₜ P :=
    { toFun := k
      invFun := kinv
      left_inv := by
        intro u
        apply Subtype.ext
        change (G.coord.symm (G.coord _)).val.1 = u.val
        rw [G.coord.symm_apply_apply]
      right_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        have he : (⟨f (kinv z).val, (kinv z).property.1,
            by change G.height (kinv z).val ≤ G.height (kinv z).val; rfl⟩ :
                ↥(G.window ∩ {w : ℝ × ℝ | G.height w.1 ≤ w.2})) = coordIn z := by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact (hAt z).symm
        change (G.coord _).val = z.val.val
        rw [he]
        exact congrArg Subtype.val (G.coord.apply_symm_apply _)
      continuous_toFun := ((continuous_subtype_val.comp
        (G.coord.continuous.comp hKCoord)).subtype_mk
          (fun u ↦ (k u).val.property)).subtype_mk (fun u ↦ (k u).property)
      continuous_invFun := ((continuous_subtype_val.comp (G.coord.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).fst).subtype_mk _ }
  let k' (u : J) : ↥Vᶜ := (k u).val
  refine ⟨J,k',hJ,hJ₀,fun _ hu ↦ hu.2,hP.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding,fun u ↦ (k u).property,?_,?_⟩
  · intro u
    exact G.read ⟨f u.val,u.property.1,by change G.height u.val ≤ G.height u.val; rfl⟩
  · intro u hu
    apply Subtype.ext
    have he : f u.val = 0 := by rw [hu]; exact Prod.ext rfl G.height_zero
    change (G.coord _).val = x
    have H : (⟨f u.val,u.property.1,by change G.height u.val ≤ G.height u.val; rfl⟩ :
        ↥(G.window ∩ {w : ℝ × ℝ | G.height w.1 ≤ w.2})) =
        ⟨0,G.window_zero,by change G.height 0 ≤ 0; rw [G.height_zero]⟩ := Subtype.ext he
    exact (congrArg (fun z ↦ (G.coord z).val) H).trans G.coord_zero

end LeanGeometry.Ilmanen1995
