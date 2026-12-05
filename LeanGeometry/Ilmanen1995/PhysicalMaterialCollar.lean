module

public import LeanGeometry.Ilmanen1995.StrictMaterialInward
public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraphSwitchLocal
public import LeanGeometry.Ilmanen1995.PhysicalBoundaryParameter
public import LeanGeometry.Ilmanen1995.GlobalInwardCollarFromLocalLifts
import LeanGeometry.Ilmanen1995.BoundaryTimeOpenCoordinates
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! # A common physical displacement gives the whole boundary collar -/

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Topology
open scoped NNReal unitInterval

private theorem isOpenEmbedding_inter_to_right
    {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (hA : IsOpen A) :
    IsOpenEmbedding (fun z : ↥(A ∩ B) ↦ (⟨z.val,z.property.2⟩ : B)) := by
  let e : ↥(A ∩ B) ≃ₜ (Subtype.val ⁻¹' A : Set B) :=
    { toFun := fun z ↦ ⟨⟨z.val,z.property.2⟩,z.property.1⟩
      invFun := fun z ↦ ⟨z.val.val,z.property,z.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact (hA.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

variable {X : Type*} [TopologicalSpace X] {p : X → ℂ} {V : Set X}

private theorem exists_local_lift_of_vertical_physicalBoundaryGraph
    (hp : Continuous p) (v : ↥Vᶜ → ℂ) (x : ↥Vᶜ)
    (G : PhysicalBoundaryGraph p V x.val) (hVert : G.linear (0,1) = v x)
    {K : ℝ≥0} {f : ℂ → ℂ} (hf : LipschitzWith K f)
    (hField : v =ᶠ[𝓝 x] f ∘ (p ∘ Subtype.val)) :
    ∃ W : Set (↥Vᶜ × I), IsOpen W ∧ (x,0) ∈ W ∧
      ∃ g : W → X, IsOpenEmbedding g ∧
        (∀ z, p (g z) = p z.val.1.val + z.val.2.val • v z.val.1) ∧
        (∀ z, z.val.2 = 0 → g z = z.val.1.val) ∧
        ∀ z, 0 < z.val.2 → g z ∈ V := by
  classical
  obtain ⟨J,k,hJ,hJ₀,hJI,hk,hkPatch,hkRead,hk₀⟩ := G.exists_boundaryParameter x.property
  have hkZero : k ⟨0,hJ₀⟩ = x := hk₀ _ rfl
  obtain ⟨L,hL⟩ := G.height_lipschitz
  let P := range k
  let κ := hk.isEmbedding.toHomeomorph
  let i (b : P) : ℝ := (κ.symm b).val
  have hI : IsOpenEmbedding i := hJ.isOpenEmbedding_subtypeVal.comp κ.symm.isOpenEmbedding
  let u (b : ↥Vᶜ) := (G.linear.symm (p b.val - p x.val)).1
  have hu (b : P) : i b = u b.val := by
    have hb : k (κ.symm b) = b.val := congrArg Subtype.val (κ.apply_symm_apply b)
    change (κ.symm b).val = (G.linear.symm (p b.val.val - p x.val)).1
    rw [← hb,hkRead,add_sub_cancel_left,G.linear.symm_apply_apply]
  have hu0 : u x = 0 := by simp [u]
  have hUC : Continuous u :=
    ((G.linear.symm.continuous.comp ((hp.comp continuous_subtype_val).sub continuous_const))).fst
  let w (s : ℝ) := p x.val + G.linear (s, G.height s)
  let a (s : ℝ) := (G.linear.symm (f (w s))).1
  let b (s : ℝ) := (G.linear.symm (f (w s))).2
  have hwLip : LipschitzOnWith
      (‖(G.linear : (ℝ×ℝ) →L[ℝ] ℂ)‖₊ * max 1 L) w J := by
    have h := G.linear.lipschitzWith.comp_lipschitzOnWith
      ((LipschitzWith.id.lipschitzOnWith (s := J)).prodMk (hL.mono hJI))
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro s hs t ht
    rw [show dist (w s) (w t) = dist (G.linear (s,G.height s)) (G.linear (t,G.height t)) by
      exact dist_add_left _ _ _]
    exact h.dist_le_mul s hs t ht
  have hLip := G.linear.symm.lipschitzWith.comp_lipschitzOnWith (hf.comp_lipschitzOnWith hwLip)
  have hAL : LipschitzOnWith _ a J := LipschitzOnWith.of_dist_le_mul (fun s hs t ht ↦
    (show dist (a s) (a t) ≤ dist (G.linear.symm (f (w s))) (G.linear.symm (f (w t))) by
      rw [Prod.dist_eq]; exact le_max_left _ _).trans (hLip.dist_le_mul s hs t ht))
  have hBL : LipschitzOnWith _ b J := LipschitzOnWith.of_dist_le_mul (fun s hs t ht ↦
    (show dist (b s) (b t) ≤ dist (G.linear.symm (f (w s))) (G.linear.symm (f (w t))) by
      rw [Prod.dist_eq]; exact le_max_right _ _).trans (hLip.dist_le_mul s hs t ht))
  obtain ⟨P',hP'Sub,hP'O,hP'₀⟩ := mem_nhds_iff.mp hField
  have hFx : f (p x.val) = v x := (hP'Sub hP'₀).symm
  have hwZero : w 0 = p x.val := by
    have hz : (0,G.height 0) = (0 : ℝ×ℝ) := Prod.ext rfl G.height_zero
    simp [w,hz]
  have hField0 : G.linear.symm (f (w 0)) = (0,1) := by
    rw [hwZero,hFx,← hVert,G.linear.symm_apply_apply]
  have ha0 : a 0 = 0 := congrArg Prod.fst hField0
  have hb0 : 0 < b 0 := by
    rw [show b 0 = 1 from congrArg Prod.snd hField0]
    exact zero_lt_one
  obtain ⟨Q,hQ,hQ₀,hQE,hSide,_,_,_⟩ := exists_graphInwardTrack_vertical_center
    hJ hJ₀ (hL.mono hJI) hAL hBL ha0 hb0
  let track := graphInwardTrack G.height a b
  let R := Q ∩ track ⁻¹' G.window
  have hR : IsOpen R := (continuousOn_iff_continuous_domRestrict.mpr hQE.continuous).isOpen_inter_preimage hQ G.window_open
  have hTrack0 : track (0,0) = 0 := by
    exact Prod.ext (by simp [track,graphInwardTrack]) (by simp [track,graphInwardTrack,G.height_zero])
  have hR₀ : (0,0) ∈ R := ⟨hQ₀, show track (0,0) ∈ G.window by rw [hTrack0]; exact G.window_zero⟩
  let Half : Set (ℝ × ℝ) := {q | 0 ≤ q.2}
  let Epi := graphEpigraph G.height
  let inR (z : R) : Q := ⟨z.val,z.property.1⟩
  have hInR : IsOpenEmbedding inR :=
    IsOpenEmbedding.of_comp inR hQ.isOpenEmbedding_subtypeVal hR.isOpenEmbedding_subtypeVal
  have hER : IsOpenEmbedding (fun z : R ↦ track z.val) := hQE.comp hInR
  let hHalf (z : R) : track z.val ∈ Epi ↔ z.val ∈ Half := (hSide z.val z.property.1).1
  let qFun (z : ↥(R ∩ Half)) : ↥(G.window ∩ Epi) :=
    ⟨track z.val,z.property.1.2,(hHalf ⟨z.val,z.property.1⟩).2 z.property.2⟩
  have hQFun : IsOpenEmbedding qFun := by
    let e : ↥(R ∩ Half) ≃ₜ {z : R | z.val ∈ Half} :=
      { toFun := fun z ↦ ⟨⟨z.val,z.property.1⟩,z.property.2⟩
        invFun := fun z ↦ ⟨z.val.val,z.val.property,z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact IsOpenEmbedding.of_comp qFun (isOpenEmbedding_inter_to_right G.window_open)
      ((isOpenEmbedding_restrict_of_side hER hHalf).comp e.isOpenEmbedding)
  let T : Set (↥Vᶜ × I) := {z | z.1 ∈ P ∧ z.2 < 1}
  obtain ⟨hT,hTime⟩ := isOpenEmbedding_boundary_time_coordinates hk.isOpen_range hI
  let d (z : ↥Vᶜ × I) : ℝ × ℝ := (u z.1,z.2.val)
  have hd : Continuous d := (hUC.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  let dT (z : T) : Half := ⟨d z.val,z.val.2.property.1⟩
  have hDT : IsOpenEmbedding dT := by
    convert hTime using 1
    funext z
    exact Subtype.ext (Prod.ext ((hu ⟨z.val.1,z.property.1⟩).symm) rfl)
  let W := T ∩ (d ⁻¹' R ∩ Prod.fst ⁻¹' P')
  have hW : IsOpen W := hT.inter ((hR.preimage hd).inter (hP'O.preimage continuous_fst))
  have hW₀ : (x,0) ∈ W := ⟨⟨⟨⟨0,hJ₀⟩,hkZero⟩,zero_lt_one⟩,
    by change (u x,0) ∈ R; rw [hu0]; exact hR₀,hP'₀⟩
  let wT (z : W) : T := ⟨z.val,z.property.1⟩
  have hWT : IsOpenEmbedding wT :=
    IsOpenEmbedding.of_comp wT hT.isOpenEmbedding_subtypeVal hW.isOpenEmbedding_subtypeVal
  let wR (z : W) : ↥(R ∩ Half) := ⟨d z.val,z.property.2.1,z.val.2.property.1⟩
  have hWR : IsOpenEmbedding wR :=
    IsOpenEmbedding.of_comp wR (isOpenEmbedding_inter_to_right hR) (hDT.comp hWT)
  let g (z : W) : X := (G.coord (qFun (wR z))).val
  have hG : IsOpenEmbedding g :=
    G.patch_open.isOpenEmbedding_subtypeVal.comp (G.coord.isOpenEmbedding.comp (hQFun.comp hWR))
  have hRead (z : W) : p (g z) = p z.val.1.val + z.val.2.val • v z.val.1 := by
    let s := κ.symm ⟨z.val.1,z.property.1.1⟩
    have hs : s.val = u z.val.1 := hu ⟨z.val.1,z.property.1.1⟩
    have hks : k s = z.val.1 := congrArg Subtype.val (κ.apply_symm_apply _)
    have hws : w s.val = p z.val.1.val := (hkRead s).symm.trans (congrArg (p ∘ Subtype.val) hks)
    have hη : f (w s.val) = v z.val.1 := by
      rw [hws]
      exact (hP'Sub z.property.2.2).symm
    have hEq :
        track (d z.val) = (s.val,G.height s.val) + z.val.2.val • G.linear.symm (v z.val.1) := by
      change track (u z.val.1,z.val.2.val) = _
      rw [← hs]
      change (s.val + z.val.2.val * a s.val,G.height s.val + z.val.2.val * b s.val) = _
      dsimp only [a,b]
      rw [hη]
      rfl
    rw [show p (g z) = p x.val + G.linear (track (d z.val)) from G.read (qFun (wR z)),
      hEq,map_add,map_smul,G.linear.apply_symm_apply,← add_assoc]
    rw [← hkRead s,hks]
  refine ⟨W,hW,hW₀,g,hG,hRead,?_,?_⟩
  · intro z hz
    apply G.injOn_patch (G.coord _).property
    · let s := κ.symm ⟨z.val.1,z.property.1.1⟩
      have hs : k s = z.val.1 := congrArg Subtype.val (κ.apply_symm_apply _)
      exact (congrArg Subtype.val hs) ▸ hkPatch s
    · rw [hRead,show z.val.2.val = 0 from congrArg Subtype.val hz,zero_smul,add_zero]
  · intro z hz
    exact (G.side (qFun (wR z))).2 ((hSide _ z.property.2.1.1).2.2 hz)

/-- Uniform one-sided collar in the actual material plane. Positive
depth lives in the true open face and may be glued by its injective
projection. The zero section is the inclusion of separate visits. -/
public theorem exists_physical_material_collar [T2Space X] [CompactSpace X]
    (hp : Continuous p) (hV : IsOpen V) (hInj : InjOn p V)
    (hGraph : ∀ x ∉ V, Nonempty (PhysicalBoundaryGraph p V x)) :
    ∃ v : ↥Vᶜ → ℂ, Continuous v ∧
      (∀ x, ∃ (K : ℝ≥0) (f : ℂ → ℂ), LipschitzWith K f ∧
        v =ᶠ[𝓝 x] f ∘ (p ∘ Subtype.val)) ∧
      ∃ a : I, 0 < a ∧ a < 1 ∧
      ∃ c : ↥Vᶜ × I → X,
        IsClosedEmbedding c ∧ IsOpen (c '' ((univ : Set ↥Vᶜ) ×ˢ Iio (1 : I))) ∧
        (∀ b, c (b,0) = b.val) ∧
        (∀ b t, p (c (b,t)) = p b.val + (inwardDepth a t).val • v b) ∧
        ∀ b t, 0 < t → c (b,t) ∈ V := by
  let : CompactSpace ↥Vᶜ := isCompact_iff_compactSpace.mp hV.isClosed_compl.isCompact
  obtain ⟨v,hv,hInward,hLocal⟩ := exists_strictMaterialInward_field hp hV hGraph
  refine ⟨v,hv,hLocal,?_⟩
  apply exists_global_inward_collar_of_local_lifts p V hInj Subtype.val Subtype.val_injective
    (fun z ↦ p z.1.val + z.2.val • v z.1)
  intro x
  obtain ⟨G⟩ := hGraph x.val x.property
  obtain ⟨r,η,hr,hrG,hη,hMargin⟩ := G.exists_transverse_secant_of_strictMaterialInward (hInward x)
  obtain ⟨H,_,hVert,_⟩ := G.exists_regraph_at_vertical_on
    (a := (G.linear.symm (v x)).1) (b := (G.linear.symm (v x)).2) hr hrG hη hMargin
  obtain ⟨K,f,hf,hF⟩ := hLocal x
  have he : G.linear ((G.linear.symm (v x)).1,(G.linear.symm (v x)).2) = v x :=
    G.linear.apply_symm_apply _
  exact exists_local_lift_of_vertical_physicalBoundaryGraph hp v x H (hVert.trans he) hf hF

end LeanGeometry.Ilmanen1995
