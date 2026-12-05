module

public import LeanGeometry.Ilmanen1995.MaterialOldSlitClosedPortPairing

/-! # Classifying the old visits at an actual splice chart -/

namespace LeanGeometry.Ilmanen1995.MaterialCutOpen

open Filter Function Set Topology

local notation "Plane" => ℝ × ℝ

/-- Each old visit at the contact is on the upper or the lower side.
Exactly one visit is upper. This uses the actual connected banks of the
old face and permits any number of existing lower branches. -/
public theorem oldSlitSplice_coarse_branch_classification
    {M : Type*} [TopologicalSpace M] {A B : Set M} (x : ↥(closure A))
    {ι : Type} (D : MaterialCenteredBankFamily A x.val ι)
    (e : OpenPartialHomeomorph M Plane) {δ : ℝ} (hδ : 0 < δ)
    (hx : x.val ∈ e.source) (hTip : e x.val = 0) (hTarget : e.target = slitTJunctionBox δ)
    (hAxis : ∀ q ∈ e.source, (e q).2 = 0 → q ∉ A)
    (hUpper : ∀ q ∈ e.source, 0 < (e q).2 → q ∈ A)
    (hPost : ∀ q ∈ e.source, 0 < (e q).2 → (q ∈ B ↔ (e q).1 ≠ 0))
    (hSub : B ⊆ A) :
    let Upper := e.symm '' (Ioo (-δ) δ ×ˢ Ioo 0 δ)
    let Lower := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) 0)
    ∃ g : MaterialBankGerm A x.val, g.IsOn Upper ∧
      ∀ k : MaterialBankGerm A x.val, (k.IsOn Upper ↔ k = g) ∧ (k.IsOn Lower ↔ k ≠ g) := by
  intro Upper Lower
  let P := Ioo (-δ) δ ×ˢ Ioo 0 δ
  have hPT : P ⊆ e.target := hTarget ▸
    prod_mono Subset.rfl (fun _ h ↦ ⟨(neg_neg_of_pos hδ).trans h.1,h.2⟩)
  have hQT : Ioo (-δ) δ ×ˢ Ioo (-δ) 0 ⊆ e.target := hTarget ▸
    prod_mono Subset.rfl (fun _ h ↦ ⟨h.1,h.2.trans hδ⟩)
  have hUp (q : M) : q ∈ Upper ↔ q ∈ e.source ∧ 0 < (e q).2 := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.map_target (hPT hz),?_⟩
      rw [e.right_inv (hPT hz)]
      exact hz.2.1
    · rintro ⟨hq,hq'⟩
      have hBox : e q ∈ slitTJunctionBox δ := hTarget ▸ e.map_source hq
      exact ⟨e q,⟨hBox.1,hq',hBox.2.2⟩,e.left_inv hq⟩
  have hLo (q : M) : q ∈ Lower ↔ q ∈ e.source ∧ (e q).2 < 0 := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.map_target (hQT hz),?_⟩
      rw [e.right_inv (hQT hz)]
      exact hz.2.2
    · rintro ⟨hq,hq'⟩
      have hBox : e q ∈ slitTJunctionBox δ := hTarget ▸ e.map_source hq
      exact ⟨e q,⟨hBox.1,hBox.2.1,hq'⟩,e.left_inv hq⟩
  have hCL : Disjoint Upper Lower := disjoint_left.mpr
    fun q hu hl ↦ (not_lt_of_ge ((hUp q).mp hu).2.le) ((hLo q).mp hl).2
  have hOpenU : IsOpen Upper := e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hPT
  have hOpenL : IsOpen Lower := e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hQT
  have hC : e.source ∩ A ⊆ Upper ∪ Lower := by
    rintro q ⟨hq,hqA⟩
    rcases lt_or_gt_of_ne (fun hz ↦ hAxis q hq hz hqA) with h | h
    · exact Or.inr ((hLo q).mpr ⟨hq,h⟩)
    · exact Or.inl ((hUp q).mpr ⟨hq,h⟩)
  have hCl : x.val ∈ closure Upper := by
    have hT : (0 : Plane) ∈ e.target := hTip ▸ e.map_source hx
    have he : e.symm 0 = x.val := hTip ▸ e.left_inv hx
    rw [← he]
    apply mem_closure_image (e.symm.continuousAt hT)
    change (0 : Plane) ∈ closure P
    rw [closure_prod_eq,closure_Ioo (neg_lt_self hδ).ne,closure_Ioo hδ.ne]
    exact ⟨⟨(neg_neg_of_pos hδ).le,hδ.le⟩,le_rfl,hδ.le⟩
  have hPA : Upper ⊆ e.source ∩ A := by
    intro q hq
    obtain ⟨hs,hp⟩ := (hUp q).mp hq
    exact ⟨hs,hUpper q hs hp⟩
  have hComp := (oldSlitSplice_local_shore_pairing e hδ hTarget hAxis hUpper hPost hSub).1
  obtain ⟨g,hg,hUnique,_⟩ := existsUnique_convex_component_endpoint.{_,0} x D e.symm
    ((convex_Ioo _ _).prod (convex_Ioo _ _)) hPT hx hCl hPA hComp
  refine ⟨g,hg,?_⟩
  intro k
  refine ⟨⟨hUnique k,fun h ↦ h.symm ▸ hg⟩,?_⟩
  constructor
  · intro hk he
    have hBoth := MaterialBankGerm.isOn_inter_iff.mpr ⟨he.symm ▸ hg,hk⟩
    exact k.not_isOn_empty (hCL.inter_eq ▸ hBoth)
  · intro hNot
    obtain ⟨i,hi,_⟩ := k.existsUnique_isOn_bank D.banks D.banks.mem_window
    obtain ⟨W,hW,hxW,hWSub,hConn⟩ := D.shrink e.source e.open_source hx
    have hWB : W ∩ D.banks.bank i ⊆ e.source ∩ A :=
      inter_subset_inter (hWSub.trans inter_subset_left) ((subset_iUnion D.banks.bank i).trans (D.banks.union_bank.symm ▸ inter_subset_right))
    have hCases := isPreconnected_iff_subset_of_disjoint.mp (hConn i).isPreconnected
      Upper Lower hOpenU hOpenL (hWB.trans hC) (by rw [hCL.inter_eq,inter_empty])
    have hOn (S : Set M) (hS : W ∩ D.banks.bank i ⊆ S) : k.IsOn S :=
      MaterialBankGerm.isOn_of_eventually_subset hi
        ((hW.eventually_mem hxW).mono fun _ hw hbank ↦ hS ⟨hw,hbank⟩)
    exact hOn Lower (hCases.resolve_left fun hU ↦ hNot (hUnique k (hOn Upper hU)))

end LeanGeometry.Ilmanen1995.MaterialCutOpen
