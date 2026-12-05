module

public import LeanGeometry.Ilmanen1995.RegularBallFinalOriginalEdgePatches
public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedEdgePatches
public import LeanGeometry.Ilmanen1995.MaterialBankGerms
import all LeanGeometry.Ilmanen1995.MaterialFaceLocalBanks
import Mathlib.Tactic.Linarith

/-! # Centered bank neighborhoods at a smooth original graph edge -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology Classical

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
private def centeredBox (b : ℝ) : Set Plane := Ioo (-b) b ×ˢ Ioo (-b) b

private def bankAxis (b : ℝ) : Option Bool → Set ℝ
  | none => Ioo (-b) b
  | some false => Ioo (-b) 0
  | some true => Ioo 0 b

private def bankRect (b : ℝ) (s : Option Bool) : Set Plane :=
  Ioo 0 b ×ˢ bankAxis b s

private theorem bankAxis_subset {b : ℝ} (hb : 0 < b) (s : Option Bool) :
    bankAxis b s ⊆ Ioo (-b) b := by
  cases s with
  | none => exact Subset.rfl
  | some s =>
    cases s
    · exact fun _ h ↦ ⟨h.1,h.2.trans hb⟩
    · exact fun _ h ↦ ⟨(neg_neg_of_pos hb).trans h.1,h.2⟩

private theorem open_bankAxis (b : ℝ) (s : Option Bool) : IsOpen (bankAxis b s) := by
  cases s with
  | none => exact isOpen_Ioo
  | some s => cases s <;> exact isOpen_Ioo

private theorem connected_bankAxis {b : ℝ} (hb : 0 < b) (s : Option Bool) :
    IsConnected (bankAxis b s) := by
  cases s with
  | none => exact isConnected_Ioo (neg_lt_self hb)
  | some s =>
    cases s
    · exact isConnected_Ioo (neg_neg_of_pos hb)
    · exact isConnected_Ioo hb

private theorem zero_mem_closure_bankAxis {b : ℝ} (hb : 0 < b) (s : Option Bool) :
    0 ∈ closure (bankAxis b s) := by
  cases s with
  | none =>
    exact subset_closure ⟨neg_neg_of_pos hb,hb⟩
  | some s =>
    cases s
    · change 0 ∈ closure (Ioo (-b) 0)
      rw [closure_Ioo (neg_neg_of_pos hb).ne]
      exact ⟨neg_nonpos.mpr hb.le,le_rfl⟩
    · change 0 ∈ closure (Ioo 0 b)
      rw [closure_Ioo hb.ne]
      exact ⟨le_rfl,hb.le⟩

private theorem box_mono {b d : ℝ} (h : b ≤ d) : centeredBox b ⊆ centeredBox d := by
  have h' : Ioo (-b) b ⊆ Ioo (-d) d := by
    exact fun _ h₀ ↦ ⟨(neg_le_neg h).trans_lt h₀.1,h₀.2.trans_le h⟩
  exact Set.prod_mono h' h'

private theorem bankRect_subset {b : ℝ} (hb : 0 < b) (s : Option Bool) :
    bankRect b s ⊆ centeredBox b :=
  Set.prod_mono (fun _ hz ↦ ⟨(neg_neg_of_pos hb).trans hz.1,hz.2⟩) (bankAxis_subset hb s)

private theorem axis_inter_small {b d : ℝ} (hb : 0 < b) (hbd : b ≤ d) (s : Option Bool) :
    bankAxis d s ∩ Ioo (-b) b = bankAxis b s := by
  have h : Ioo (-b) b ⊆ Ioo (-d) d :=
    fun _ h₀ ↦ ⟨(neg_le_neg hbd).trans_lt h₀.1,h₀.2.trans_le hbd⟩
  cases s with
  | none => exact inter_eq_right.mpr h
  | some s =>
    cases s
    · ext v
      exact ⟨fun hv ↦ ⟨hv.2.1,hv.1.2⟩,
        fun hv ↦ ⟨⟨(neg_le_neg hbd).trans_lt hv.1,hv.2⟩,hv.1,hv.2.trans hb⟩⟩
    · ext v
      exact ⟨fun hv ↦ ⟨hv.1.1,hv.2.2⟩,
        fun hv ↦ ⟨⟨hv.1,hv.2.trans_le hbd⟩,(neg_neg_of_pos hb).trans hv.1,hv.2⟩⟩

private theorem bankRect_inter_small {b d : ℝ} (hb : 0 < b) (hbd : b ≤ d)
    (s : Option Bool) : centeredBox b ∩ bankRect d s = bankRect b s := by
  ext z
  constructor
  · rintro ⟨hbox,hsect⟩
    exact ⟨⟨hsect.1.1,hbox.1.2⟩,axis_inter_small hb hbd s ▸ ⟨hsect.2,hbox.2⟩⟩
  · intro hz
    have hAxis : z.2 ∈ bankAxis d s ∩ Ioo (-b) b := (axis_inter_small hb hbd s).symm ▸ hz.2
    exact ⟨⟨⟨(neg_neg_of_pos hb).trans hz.1.1,hz.1.2⟩,hAxis.2⟩,
      ⟨⟨hz.1.1,hz.1.2.trans_le hbd⟩,hAxis.1⟩⟩

private theorem zero_mem_closure_bankRect {b : ℝ} (hb : 0 < b) (s : Option Bool) :
    (0 : Plane) ∈ closure (bankRect b s) := by
  rw [bankRect,closure_prod_eq,closure_Ioo hb.ne]
  exact ⟨⟨le_rfl,hb.le⟩,zero_mem_closure_bankAxis hb s⟩

private theorem box_eq_ball (b : ℝ) : centeredBox b = Metric.ball (0 : Plane) b := by
  change Ioo (-b) b ×ˢ Ioo (-b) b = Metric.ball ((0 : ℝ),(0 : ℝ)) b
  rw [← ball_prod_same]
  simp only [Real.ball_eq_Ioo,zero_sub,zero_add]

private theorem exists_stable_rectangular_window
    {M ι : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M Plane)
    {A : Set M} {x : M} (B : MaterialFaceLocalBanks A x ι)
    {d : ℝ} (hd : 0 < d) (hTip : e.symm 0 = x) (h0 : (0 : Plane) ∈ e.target)
    (hWindow : B.window = e.symm '' centeredBox d) (s : ι → Option Bool)
    (hBank : ∀ i, B.bank i = e.symm '' bankRect d (s i))
    (hT : ∀ i, bankRect d (s i) ⊆ e.target) :
    (∀ i, x ∈ closure (B.bank i)) ∧
    ∀ W : Set M, IsOpen W → x ∈ W → ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      V ⊆ W ∩ B.window ∧ ∀ i, IsConnected (V ∩ B.bank i) := by
  have hc : ContinuousAt e.symm (0 : Plane) := e.symm.continuousAt h0
  refine ⟨fun i ↦ ?_,?_⟩
  · rw [hBank,← hTip]
    exact mem_closure_image hc (zero_mem_closure_bankRect hd (s i))
  · intro W hW hxW
    have hN : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (0 : Plane) :=
      inter_mem (e.open_target.mem_nhds h0) (hc.preimage_mem_nhds (hTip.symm ▸ hW.mem_nhds hxW))
    obtain ⟨ε,hε,hNear⟩ := Metric.mem_nhds_iff.mp hN
    let b := min ε d / 2
    have hb : 0 < b := half_pos (lt_min hε hd)
    have hbε : b ≤ ε := (half_le_self (lt_min hε hd).le).trans (min_le_left _ _)
    have hbd : b ≤ d := (half_le_self (lt_min hε hd).le).trans (min_le_right _ _)
    have hB : centeredBox b ⊆ e.target ∩ e.symm ⁻¹' W :=
      (box_eq_ball b).subset.trans ((Metric.ball_subset_ball hbε).trans hNear)
    let V := e.symm '' centeredBox b
    have hz : (0 : Plane) ∈ centeredBox b := ⟨⟨neg_neg_of_pos hb,hb⟩,⟨neg_neg_of_pos hb,hb⟩⟩
    refine ⟨V,e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo)
      (hB.trans inter_subset_left),⟨0,hz,hTip⟩,?_,?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨(hB ht).2,hWindow.symm ▸ mem_image_of_mem _ (box_mono hbd ht)⟩
    · intro i
      have hT' : bankRect b (s i) ⊆ e.target := (bankRect_subset hb _).trans
        (hB.trans inter_subset_left)
      have hSmall : V ∩ B.bank i = e.symm '' bankRect b (s i) := by
        rw [hBank,← bankRect_inter_small hb hbd]
        exact (image_inter_on (fun _ hi _ hj he ↦
          e.symm.injOn (hT i hi) (hB hj).1 he)).symm
      rw [hSmall]
      exact ((isConnected_Ioo hb).prod (connected_bankAxis hb (s i))).image _
        (e.continuousOn_symm.mono hT')


private theorem centered_banks_pullback
    {M : Type*} {ι : Type} [TopologicalSpace M] {A : Set M} {x : M}
    (a : OpenPartialHomeomorph M Plane) (hAS : A ⊆ a.source) (hxS : x ∈ a.source)
    (B : MaterialCenteredBankFamily (a '' A) (a x) ι) (hWT : B.banks.window ⊆ a.target) :
    Nonempty (MaterialCenteredBankFamily A x ι) := by
  let C := B.banks.ofChart a hAS hxS hWT
  have haX := a.left_inv hxS
  have hξ : a x ∈ a.target := a.map_source hxS
  have hCCont : ContinuousAt a.symm (a x) := a.symm.continuousAt hξ
  have hBankTarget (i : ι) : B.banks.bank i ⊆ a.target :=
    (subset_iUnion B.banks.bank i).trans (B.banks.union_bank.symm ▸ inter_subset_left.trans hWT)
  refine ⟨⟨C,fun i ↦ ?_,?_⟩⟩
  · change x ∈ closure (a.symm '' B.banks.bank i)
    have hh : a.symm (a x) ∈ closure (a.symm '' B.banks.bank i) :=
      mem_closure_image hCCont (B.approaches i)
    exact Eq.mp (congrArg (fun t : M ↦ t ∈ closure (a.symm '' B.banks.bank i)) haX) hh
  · intro W hW hxW
    let N := a '' (W ∩ a.source)
    have hN : IsOpen N := a.isOpen_image_of_subset_source (hW.inter a.open_source) inter_subset_right
    have hxN : a x ∈ N := mem_image_of_mem _ ⟨hxW,hxS⟩
    obtain ⟨Q,hQ,hxQ,hQS,hConn⟩ := B.shrink N hN hxN
    let V := a.symm '' Q
    have hQT := hQS.trans (inter_subset_right.trans hWT)
    refine ⟨V,a.isOpen_image_symm_of_subset_target hQ hQT,⟨a x,hxQ,haX⟩,?_,?_⟩
    · change V ⊆ W ∩ (a.symm '' B.banks.window)
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨z,hz,hzEq⟩ := (hQS ht).1
      exact ⟨(hzEq ▸ a.left_inv hz.2).symm ▸ hz.1,⟨t,(hQS ht).2,rfl⟩⟩
    · intro i
      change IsConnected ((a.symm '' Q) ∩ (a.symm '' B.banks.bank i))
      rw [← image_inter_on (fun _ hi _ hj h ↦ a.symm.injOn (hBankTarget i hi) (hQT hj) h)]
      exact (hConn i).image _ (a.continuousOn_symm.mono (inter_subset_left.trans hQT))

private theorem slit_bank_rect (e : OpenPartialHomeomorph Plane Plane) (b : ℝ) (s : Bool) :
    slitHalfEdgePatch e s '' (Ioo 0 b ×ˢ Ioo 0 b) = e.symm '' bankRect b (some s) := by
  cases s
  · ext x
    constructor
    · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
      exact ⟨(t,-u),⟨ht,neg_lt_neg hu.2,neg_neg_of_pos hu.1⟩,rfl⟩
    · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
      exact ⟨(t,-u),⟨ht,neg_pos.mpr hu.2,neg_lt.mp hu.1⟩,by simp [slitHalfEdgePatch]⟩
  · rfl

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

private theorem slit_hit_parameters (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length)
    {x : M} (hX : x ∈ F.path ⟨f,k⟩ '' I) (hx : x ∈ D.graph) :
    ∃ z w : ℂ, ((z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val]) ∧
      (F.chart f).symm z = x := by
  obtain ⟨t,ht,hEq⟩ := hX
  by_cases h0 : t = 0
  · subst t
    exact ⟨_,_,Or.inl rfl,by simpa only [MaterialFaceSlitFamily.path,lineMap_apply_zero,List.get_eq_getElem] using hEq⟩
  by_cases h1 : t = 1
  · subst t
    exact ⟨_,_,Or.inr rfl,by simpa only [MaterialFaceSlitFamily.path,lineMap_apply_one,List.get_eq_getElem] using hEq⟩
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
  exact ((connectedComponentIn_subset U _ (F.open_path_subset_face ⟨f,k⟩ ⟨t,ht',hEq⟩)).2 hx).elim

/-- At a smooth original edge, each actual bank of the final material face
reaches the center. All banks restrict together to connected nonempty sets
in arbitrarily small open neighborhoods. The two-bank case is selected
exactly when the original edge point is hit by a slit of this face. -/
public theorem exists_centered_finalFace_banks_of_one_active_score (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    (i : Option (Fin D.n)) (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0) :
    Nonempty (MaterialCenteredBankFamily (F.finalFace f) x
      (if x ∈ F.closedFaceSlits f then Bool else Unit)) := by
  classical
  let a := S.charts j
  have hS : closure (connectedComponentIn U (F.representative f).val) ⊆ a.source := by
    have h := F.closure_source f
    rw [hChart,materialComplexChart_source] at h
    exact h
  have hA : F.finalFace f ⊆ a.source := sdiff_subset.trans (subset_closure.trans hS)
  have hxS : x ∈ a.source := hS hx
  by_cases hHit : x ∈ F.closedFaceSlits f
  · rw [ite_eq_left hHit]
    obtain ⟨k,hk⟩ := mem_iUnion.mp hHit
    have hxG : x ∈ D.graph := mem_iUnion.mpr ⟨i,hi⟩
    obtain ⟨z,w,hDir,hz⟩ := D.slit_hit_parameters F f k hk hxG
    have hG : (F.chart f).symm z ∈ D.graph := hz.symm ▸ hxG
    obtain ⟨e,δ,hδ,hp,hW,hWT,hBank,hDis,_,_,hCover,_,_,_,_,_,_,hCenter,hBox⟩ :=
      D.exists_C2_final_original_edge_slit_patches_with_box hr hC2 F f j hChart hMin k hDir hG
    let O (s : Bool) := slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
    let W := e.symm '' centeredBox δ
    have hZX : a x = Complex.equivRealProdCLM z := by
      have hZT : z ∈ (F.chart f).target := by
        apply F.segment_target f k
        rcases hDir with h | h
        · rw [← h]; exact left_mem_segment ℝ _ _
        · rw [← h]; exact right_mem_segment ℝ _ _
      have hTmp := (F.chart f).right_inv hZT
      rw [hz,hChart] at hTmp
      exact congrArg Complex.equivRealProdCLM hTmp
    let B : MaterialFaceLocalBanks (a '' F.finalFace f) (a x) Bool :=
      ⟨W,hW,hZX.symm ▸ hp,O,fun s ↦ (hBank s).1,fun s ↦ (hBank s).2.1,
        (by intro s t hst; cases s <;> cases t <;> first | exact (hst rfl).elim | exact hDis | exact hDis.symm),by
          have hO : (⋃ s, O s) = O true ∪ O false := by
            ext p
            constructor
            · intro h
              obtain ⟨s,hs⟩ := mem_iUnion.mp h
              cases s
              · exact Or.inr hs
              · exact Or.inl hs
            · rintro (hh | hh)
              · exact mem_iUnion.mpr ⟨true,hh⟩
              · exact mem_iUnion.mpr ⟨false,hh⟩
          exact hO.trans hCover.symm⟩
    have h0 : (0 : Plane) ∈ e.target := hBox ⟨⟨neg_nonpos.mpr hδ.le,hδ.le⟩,⟨neg_nonpos.mpr hδ.le,hδ.le⟩⟩
    have hTarget (s : Bool) : bankRect δ (some s) ⊆ e.target :=
      (bankRect_subset hδ _).trans ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hBox)
    obtain ⟨hApproach,hShrink⟩ := exists_stable_rectangular_window e B hδ
      (hCenter.trans hZX.symm) h0 rfl some (slit_bank_rect e δ) hTarget
    exact centered_banks_pullback a hA hxS ⟨B,hApproach,hShrink⟩ hWT
  · rw [ite_eq_right hHit]
    obtain ⟨e,δ,hδ,hp,hW,hWT,hCenter,_,hQ,hO,hConn,_,_,_,_,hFace,_,_⟩ :=
      D.exists_C2_unmarked_original_edge_patch hr F f j hChart i (hC2 i j) hx hi hOnly hHit
    let W := e.symm '' centeredBox δ
    let O := e.symm '' bankRect δ none
    let B : MaterialFaceLocalBanks (a '' F.finalFace f) (a x) Unit :=
      ⟨W,hW,hp,fun _ ↦ O,fun _ ↦ hO,fun _ ↦ hConn,
        (by intro s t hst; exact (hst (Subsingleton.elim _ _)).elim),
        (by rw [iUnion_const]; exact hFace.symm)⟩
    have h0 : (0 : Plane) ∈ e.target := hQ ⟨⟨le_rfl,hδ.le⟩,⟨neg_nonpos.mpr hδ.le,hδ.le⟩⟩
    have hTarget : bankRect δ none ⊆ e.target :=
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hQ
    obtain ⟨hApproach,hShrink⟩ := exists_stable_rectangular_window e B hδ hCenter h0
      rfl (fun _ ↦ none) (fun _ ↦ rfl) (fun _ ↦ hTarget)
    exact centered_banks_pullback a hA hxS ⟨B,hApproach,hShrink⟩ hWT

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
