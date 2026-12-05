module

public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraph
public import LeanGeometry.Ilmanen1995.LipschitzGraphSwitch
import Mathlib.Tactic.Ring

/-! # Recoordinating the same physical boundary visit -/

namespace LeanGeometry.Ilmanen1995

open Set Function Metric Topology
open scoped NNReal

/-- The graph switch is a continuous linear equivalence of coordinate planes. -/
@[expose] public noncomputable def graphSwitchLinear (a b : ℝ) (h : 0 < a^2+b^2) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    { toEquiv := (graphSwitchHomeomorph a b h).toEquiv
      map_add' z w := by
        change graphSwitchCoordinates a b (z+w) =
          graphSwitchCoordinates a b z + graphSwitchCoordinates a b w
        apply Prod.ext <;> simp only [graphSwitchCoordinates,Prod.fst_add,Prod.snd_add]
        · ring
        · rw [← add_div]; congr 1; ring
      map_smul' t z := by
        change graphSwitchCoordinates a b (t • z) = t • graphSwitchCoordinates a b z
        apply Prod.ext <;> simp only [graphSwitchCoordinates,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        · ring
        · rw [← mul_div_assoc]; congr 1; ring }
  continuous_toFun := (graphSwitchHomeomorph a b h).continuous
  continuous_invFun := (graphSwitchHomeomorph a b h).symm.continuous

variable {X : Type*} [TopologicalSpace X] {p : X → ℂ} {V : Set X} {x : X}

/-- Change the vertical direction of an actual physical graph at the same
boundary visit. The new patch is an open subset of the old patch. Its
coordinate readout is the exact linear switch, and the strict interior
continues to be the positive side of the new Lipschitz graph. -/
public theorem PhysicalBoundaryGraph.exists_regraph_at_vertical
    (G : PhysicalBoundaryGraph p V x) {a b η : ℝ} (hη : 0 < η)
    (hMargin : ∀ ⦃u v⦄, u ∈ Ioo (-G.r) G.r → v ∈ Ioo (-G.r) G.r → u < v →
      η*(v-u) ≤ b*(v-u)-a*(G.height v-G.height u)) :
    ∃ H : PhysicalBoundaryGraph p V x,
      H.patch ⊆ G.patch ∧ H.linear (0,1) = G.linear (a,b) ∧
      ∀ w, H.linear (graphSwitchCoordinates a b w) = G.linear w := by
  let J := Ioo (-G.r) G.r
  have hJ0 : (0 : ℝ) ∈ J := ⟨neg_neg_of_pos G.r_pos,G.r_pos⟩
  obtain ⟨L,hL⟩ := G.height_lipschitz
  obtain ⟨hNorm,hK,θ,ψ,_,hψ,_,hRead,hSide⟩ :=
    exists_regraph_of_uniform_transverse_slope G.height isOpen_Ioo ⟨0,hJ0⟩ hL hη hMargin
  let τ (u : ℝ) := b*u-a*G.height u
  let K := τ '' J
  have hτ0 : τ 0 = 0 := by simp [τ,G.height_zero]
  have hK0 : (0 : ℝ) ∈ K := hτ0 ▸ mem_image_of_mem τ hJ0
  have hψ0 : ψ 0 = 0 := by
    have hh := (hRead 0 hJ0).2
    change ψ (τ 0) = _ at hh
    simpa [hτ0,G.height_zero] using hh
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hK 0 hK0
  let I := Ioo (-r) r
  have hIK : I ⊆ K := by
    simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hBall
  have hI0 : (0 : ℝ) ∈ I := ⟨neg_neg_of_pos hr,hr⟩
  let e := graphSwitchLinear a b hNorm
  let W := e.symm ⁻¹' G.window ∩ Prod.fst ⁻¹' I
  have hW : IsOpen W := (G.window_open.preimage e.symm.continuous).inter
    (isOpen_Ioo.preimage continuous_fst)
  have hW0 : (0 : ℝ × ℝ) ∈ W := ⟨by simpa only [mem_preimage,map_zero] using G.window_zero,hI0⟩
  let Old := ↥(G.window ∩ {q : ℝ × ℝ | G.height q.1 ≤ q.2})
  let New := ↥(W ∩ {q : ℝ × ℝ | ψ q.1 ≤ q.2})
  let R : Set Old := {z | (e z.val).1 ∈ I}
  have hR : IsOpen R := isOpen_Ioo.preimage ((e.continuous.comp continuous_subtype_val).fst)
  have hSide' (q : ℝ × ℝ) (hq : q ∈ W) :
      (G.height (e.symm q).1 < (e.symm q).2 ↔ ψ q.1 < q.2) ∧
      (G.height (e.symm q).1 ≤ (e.symm q).2 ↔ ψ q.1 ≤ q.2) := by
    have hEq : graphSwitchCoordinates a b (e.symm q) = q := e.apply_symm_apply q
    have hj : (e.symm q).1 ∈ J := G.window_x hq.1
    have h := hSide (e.symm q) hj (hEq.symm ▸ hIK hq.2)
    rw [hEq] at h
    exact h
  let toOld (q : New) : Old :=
    ⟨e.symm q.val,q.property.1.1,(hSide' q.val q.property.1).2.mpr q.property.2⟩
  let back (z : R) : New := by
    have hz : e z.val.val ∈ W := by
      refine ⟨?_, z.property⟩
      change e.symm (e z.val.val) ∈ G.window
      rw [e.symm_apply_apply]
      exact z.val.property.1
    refine ⟨e z.val.val,hz,(hSide' _ hz).2.mp ?_⟩
    rw [e.symm_apply_apply]
    exact z.val.property.2
  have hToOld (q : New) : toOld q ∈ R := by
    change (e (e.symm q.val)).1 ∈ I
    rw [e.apply_symm_apply]
    exact q.property.1.2
  have hToC : Continuous toOld :=
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk (fun q ↦ (toOld q).property)
  have hBackC : Continuous back :=
    (e.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      (fun z ↦ (back z).property)
  let H₀ : New ≃ₜ R :=
    { toFun := fun q ↦ ⟨toOld q,hToOld q⟩
      invFun := back
      left_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.val)
      right_inv := fun z ↦ Subtype.ext (Subtype.ext (e.symm_apply_apply z.val.val))
      continuous_toFun := hToC.subtype_mk hToOld
      continuous_invFun := hBackC }
  let f : New → X := fun q ↦ (G.coord (toOld q)).val
  have hf : IsOpenEmbedding f :=
    G.patch_open.isOpenEmbedding_subtypeVal.comp (G.coord.isOpenEmbedding.comp
      (hR.isOpenEmbedding_subtypeVal.comp H₀.isOpenEmbedding))
  let H : PhysicalBoundaryGraph p V x :=
    { linear := e.symm.trans G.linear
      r := r
      r_pos := hr
      height := ψ
      height_zero := hψ0
      height_lipschitz := ⟨_,hψ.mono hIK⟩
      window := W
      window_open := hW
      window_zero := hW0
      window_x := inter_subset_right
      patch := range f
      patch_open := hf.isOpen_range
      coord := hf.isEmbedding.toHomeomorph
      coord_zero := by
        change (G.coord (toOld ⟨0,hW0,by simp [hψ0]⟩)).val = x
        have h0 : toOld ⟨0,hW0,by simp [hψ0]⟩ =
            ⟨0,G.window_zero,by simp [G.height_zero]⟩ :=
          Subtype.ext e.symm.map_zero
        rw [h0]
        exact G.coord_zero
      read := fun q ↦ G.read (toOld q)
      side := fun q ↦ (G.side (toOld q)).trans (hSide' _ q.property.1).1 }
  refine ⟨H,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (G.coord (toOld z)).property
  · change G.linear (e.symm (0,1)) = G.linear (a,b)
    congr 1
    apply e.injective
    rw [e.apply_symm_apply]
    change (0,1) = graphSwitchCoordinates a b (a,b)
    apply Prod.ext
    · simp only [graphSwitchCoordinates]
      ring
    · change 1 = (a*a+b*b)/(a^2+b^2)
      rw [show a*a+b*b=a^2+b^2 by ring, div_self hNorm.ne']
  · intro w
    change G.linear (e.symm (e w)) = G.linear w
    rw [e.symm_apply_apply]

end LeanGeometry.Ilmanen1995
