module

public import LeanGeometry.Ilmanen1995.RadialPiecewiseInward

/-! # The literal inward graph product on one actual cut-open shore -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} {x : M} {m : ℕ}

set_option maxHeartbeats 500000 in
/-- A local portion of the true cut-open shore has an explicit inward
product chart. Its projection is the literal translated graph in the
material slit chart. The opposite visits on the same physical rays
are excluded by the actual side-germ condition. -/
public theorem MaterialSlitRadialBankBasis.exists_lifted_inwardProduct
    (hA : IsOpen A) (B : MaterialSlitRadialBankBasis A x m) (i : Fin m)
    (hWidth : B.nodes i.succ - B.nodes i.castSucc < 1)
    (hLocal : ∀ z : ↥(closure A), ∃ ι : Type, Finite ι ∧
      Nonempty (MaterialCenteredBankFamily A z.val ι))
    {r : ℝ} (hr : 0 < r) (hrR : r < B.radius) :
    let G := slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ)
    let U := MaterialCutOpen.lift (A := A) (B.window r) (B.bank B.radius i)
    IsOpen U ∧
      ∃ H : ↥{w : ℝ × ℝ | ‖G w‖ < r ∧ 0 ≤ w.2} ≃ₜ U,
        (∀ w, (H w).val.project.val = B.chart (G w.val)) ∧
        (∀ w, (H w).val ∈ MaterialCutOpen.boundary A ↔ w.val.2 = 0) ∧
        ∀ (w : ↥{w : ℝ × ℝ | ‖G w‖ < r ∧ 0 ≤ w.2}), w.val = 0 →
          ∀ q ∈ U, q.project.val = x → (H w).val = q := by
  intro G U
  let D := closure (B.bank r i)
  let C := B.centeredFamily
  let x' : ↥(closure A) := ⟨x,by
    have hBank := (B.localBanks B.radius_pos le_rfl).union_bank
    have hSub : B.bank B.radius i ⊆ A :=
      (subset_iUnion (B.bank B.radius) i).trans (hBank ▸ inter_subset_right)
    exact closure_mono hSub (B.mem_closure_bank B.radius_pos le_rfl i)⟩
  have hBA : B.bank r i ⊆ A := (subset_iUnion (B.bank r) i).trans
    ((B.localBanks hr hrR.le).union_bank ▸ inter_subset_right)
  have hDA : D ⊆ closure A := closure_mono hBA
  have hBankSub : B.bank r i ⊆ B.bank B.radius i := by
    rw [← B.bank_inter_window hrR.le le_rfl i]
    exact inter_subset_left
  let S := slitClosedRadialSector B.base r (B.nodes i.castSucc) (B.nodes i.succ)
  have hSS : S ⊆ B.chart.source :=
    (slitClosedRadialSector_subset_closedBall _ _ _ _).trans
      ((closedBall_subset_closedBall hrR.le).trans B.source)
  have hD : IsCompact D := by
    change IsCompact (closure (B.bank r i))
    rw [B.closure_bank hr hrR.le i]
    exact (isCompact_slitClosedRadialSector _ _ _ _).image_of_continuousOn
      (B.chart.continuousOn.mono hSS)
  let K : Set ↥(closure A) := Subtype.val ⁻¹' D
  have hK : IsCompact K := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr hDA]
    exact hD
  have hKW : K ⊆ Subtype.val ⁻¹' C.banks.window := by
    intro z hz
    change z.val ∈ closure (B.bank r i) at hz
    rw [B.closure_bank hr hrR.le i] at hz
    obtain ⟨u,hu,he⟩ := hz
    exact ⟨u,closedBall_subset_ball hrR (slitClosedRadialSector_subset_closedBall _ _ _ _ hu),he⟩
  have hUnique (z : K) : ∃! g : MaterialBankGerm A z.val.val, g.IsOn (B.bank B.radius i) := by
    obtain ⟨ι,_,⟨L⟩⟩ := hLocal z.val
    apply MaterialBankGerm.existsUnique_isOn_of_connected_restrictions
      C.banks i L (hKW z.property) (closure_mono hBankSub z.property)
    exact fun W hW hz ↦ B.exists_connected_restriction_of_bank i hWidth B.radius_pos le_rfl
      (closure_mono hBankSub z.property) hW hz
  let P := MaterialCutOpen.bankPatch (x := x') C K i
  let f : P → K := fun q ↦ ⟨q.val.project,q.property.1⟩
  have hCont : Continuous f :=
    (MaterialCutOpen.continuous_project.comp continuous_subtype_val).subtype_mk _
  have hInj : Injective f := by
    rintro ⟨⟨y,g⟩,hg⟩ ⟨⟨z,k⟩,hk⟩ he
    have hyK : y ∈ K := hg.1
    have hyz : y = z := congrArg Subtype.val he
    subst z
    obtain ⟨w,_,hw⟩ := hUnique ⟨y,hyK⟩
    exact Subtype.ext (congrArg (MaterialCutOpen.mk y) ((hw g hg.2.2).trans (hw k hk.2.2).symm))
  have hSurj : Surjective f := by
    intro z
    obtain ⟨g,hg,_⟩ := hUnique z
    exact ⟨⟨⟨z.val,g⟩,z.property,hKW z.property,hg⟩,rfl⟩
  let : CompactSpace P := isCompact_iff_compactSpace.mp (MaterialCutOpen.isCompact_bankPatch (x := x')
    C hKW hK i (MaterialCutOpen.isProperMap_project hLocal))
  let E : P ≃ₜ K := (Equiv.ofBijective f ⟨hInj,hSurj⟩).toHomeomorphOfContinuousClosed
    hCont hCont.isClosedMap
  let J : K ≃ₜ D :=
    { toFun := fun z ↦ ⟨z.val.val,z.property⟩
      invFun := fun z ↦ ⟨⟨z.val,hDA z.property⟩,z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let T : Set (ℝ × ℝ) := {w | ‖G w‖ ≤ r ∧ 0 ≤ w.2}
  let T' : Set (ℝ × ℝ) := {w | ‖G w‖ < r ∧ 0 ≤ w.2}
  let E₀ : T ≃ₜ S := G.subtype
    (fun w ↦ (slitBankInwardProduct_sector_iff B.base (B.strictMono_nodes Fin.castSucc_lt_succ)
      hWidth w).2.symm)
  let E₁ := B.chart.homeomorphOfImageSubsetSource hSS (B.closure_bank hr hrR.le i).symm
  let Λ : T ≃ₜ P := ((E₀.trans E₁).trans J.symm).trans E.symm
  have hRead (w : T) : (Λ w).val.project.val = B.chart (G w.val) := by
    have he := congrArg (fun z : K ↦ z.val.val) (E.apply_symm_apply (J.symm ((E₀.trans E₁) w)))
    exact he
  have hUP : U ⊆ P := by
    intro q hq
    have hCl := MaterialBankGerm.mem_closure_of_isOn hq.2
    have hWindow : q.project.val ∈ B.window r := hq.1
    have hKq : q.project ∈ K := by
      change q.project.val ∈ closure (B.bank r i)
      rw [← B.closure_bank_inter_closedBall hr hrR.le le_rfl i]
      exact ⟨hCl,image_mono ball_subset_closedBall hWindow⟩
    exact ⟨hKq,hKW hKq,hq.2⟩
  have hRestr (w : T) : ‖G w.val‖ < r ↔ (Λ w).val ∈ U := by
    constructor
    · intro hw
      exact ⟨⟨G w.val,by rwa [mem_ball,dist_zero_right],(hRead w).symm⟩,(Λ w).property.2.2⟩
    · intro hw
      obtain ⟨u,hu,he⟩ := hw.1
      have huS := (ball_subset_closedBall.trans
        ((closedBall_subset_closedBall hrR.le).trans B.source)) hu
      have hG : G w.val ∈ B.chart.source := hSS (E₀ w).property
      have hEq := B.chart.injOn hG huS ((hRead w).symm.trans he.symm)
      rwa [hEq,← dist_zero_right]
  let θ₀ : T' ≃ₜ {w : T // ‖G w.val‖ < r} :=
    { toFun := fun w ↦ ⟨⟨w.val,w.property.1.le,w.property.2⟩,w.property.1⟩
      invFun := fun w ↦ ⟨w.val.val,w.property,w.val.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let θ₁ : {q : P // q.val ∈ U} ≃ₜ U :=
    { toFun := fun q ↦ ⟨q.val.val,q.property⟩
      invFun := fun q ↦ ⟨⟨q.val,hUP q.property⟩,q.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let H := (θ₀.trans (Λ.subtype hRestr)).trans θ₁
  have hH (w : T') : (H w).val.project.val = B.chart (G w.val) := hRead (θ₀ w).val
  refine ⟨MaterialCutOpen.isOpen_lift (B.localBanks hr hrR.le).isOpen_window
    ((B.localBanks B.radius_pos le_rfl).open_bank i),H,hH,?_,?_⟩
  · intro w
    have hP : (H w).val.project.val ∈ closure (B.bank r i) := (Λ (θ₀ w).val).property.1
    have hW : (H w).val.project.val ∈ B.window r := (H w).property.1
    have hA' : (H w).val.project.val ∈ A ↔ (H w).val.project.val ∈ B.bank r i := by
      refine ⟨fun h ↦ ?_,fun h ↦ hBA h⟩
      change (H w).val.project.val ∈ (B.localBanks hr hrR.le).bank i
      rw [← (B.localBanks hr hrR.le).closure_bank_inter_window_face i]
      exact ⟨hP,hW,h⟩
    have hPos := (B.inwardProduct_bank_readout i hWidth hr hrR.le w.val w.property.1).1
    rw [← hH w] at hPos
    change (H w).val.project.val ∈ frontier A ↔ w.val.2 = 0
    rw [hA.frontier_eq]
    change (H w).val.project.val ∈ closure A ∧ (H w).val.project.val ∉ A ↔ w.val.2 = 0
    rw [and_iff_right (H w).val.project.property,hA',hPos,not_lt]
    exact ⟨fun h ↦ le_antisymm h w.property.2,fun h ↦ by rw [h]⟩
  · intro w hw q hq hxq
    have hz : (H w).val.project.val = x := by
      rw [hH w,hw]
      change B.chart (slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ) 0) = x
      rw [slitBankInwardProduct_zero,B.center]
    have hh : f (Λ (θ₀ w).val) = f ⟨q,hUP hq⟩ := Subtype.ext (Subtype.ext (hz.trans hxq.symm))
    exact congrArg Subtype.val (hInj hh)

namespace MaterialFaceSlitFamily

variable [LocallyConnectedSpace M] {U V : Set M} {ι : Type*} [Finite ι]
  [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U)
  (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

include data in
/-- At a marked internal slit visit the true native bank admits an
explicit graph collar product centered at that very visit. In the
chosen material chart, increasing height moves in one fixed vector. -/
public theorem exists_lifted_inwardProduct_of_internal_mark
    (hU : IsOpen U) (hOutside : ∀ j, Disjoint (α j '' Icc 0 1) U)
    (hx : x ∈ connectedComponentIn U (F.representative f).val) (hMark : x ∈ V)
    (hCut : ∃ j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' Icc 0 1)
    (hLocal : ∀ z : ↥(closure (F.finalFace f)), ∃ J : Type, Finite J ∧
      Nonempty (MaterialCenteredBankFamily (F.finalFace f) z.val J))
    (q : MaterialCutOpen (F.finalFace f)) (hq : q.project.val = x) :
    ∃ (m : ℕ) (B : MaterialSlitRadialBankBasis (F.finalFace f) x m) (i : Fin m) (r : ℝ),
      let G := slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ)
      let W : Set (ℝ × ℝ) := {w | ‖G w‖ < r ∧ 0 ≤ w.2}
      let U' := MaterialCutOpen.lift (A := F.finalFace f) (B.window r) (B.bank B.radius i)
      2 ≤ m ∧ B.nodes i.succ - B.nodes i.castSucc < 1 ∧ 0 < r ∧ r < B.radius ∧
        IsOpen U' ∧ ∃ H : W ≃ₜ U',
          (∀ w, (H w).val.project.val = B.chart (G w.val)) ∧
          (∀ w, (H w).val ∈ MaterialCutOpen.boundary (F.finalFace f) ↔ w.val.2 = 0) ∧
          ∀ w : W, w.val = 0 → (H w).val = q := by
  obtain ⟨m,hm,⟨B⟩⟩ := F.exists_radial_bank_basis_two_le_of_mem_internal_mark α data f
    hU hOutside hx hMark hCut
  let r := B.radius / 2
  have hr : 0 < r := half_pos B.radius_pos
  have hrR : r < B.radius := half_lt_self B.radius_pos
  have hFace : IsOpen (F.finalFace f) := by
    rw [F.finalFace_eq_inter_finalRegion]
    exact (hU.connectedComponentIn).inter (F.isOpen_finalRegion hU)
  have hWin : q.project.val ∈ (B.localBanks B.radius_pos le_rfl).window :=
    hq.symm ▸ (B.localBanks B.radius_pos le_rfl).mem_window
  obtain ⟨i,hi,_⟩ := q.side.existsUnique_isOn_bank (B.localBanks B.radius_pos le_rfl) hWin
  have hWidth := B.width_lt_one_of_two_le hm i
  obtain ⟨hOpen,H,hRead,hBoundary,hOrigin⟩ :=
    B.exists_lifted_inwardProduct hFace i hWidth hLocal hr hrR
  refine ⟨m,B,i,r,hm,hWidth,hr,hrR,hOpen,H,hRead,hBoundary,fun w hw ↦ ?_⟩
  exact hOrigin w hw q ⟨hq.symm ▸ (B.localBanks hr hrR.le).mem_window,hi⟩ hq

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
