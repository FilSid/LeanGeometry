module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary

/-! # Forgetting cuts between two actual nested material regions -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

namespace MaterialBankGerm

variable {M : Type*} [TopologicalSpace M] {A B : Set M} {x : M}

/-- A finer side eventually lies in every open-point set of the coarser
side. Both sides are based at the same physical material point. -/
@[expose] public def Refines (g : MaterialBankGerm B x) (h : MaterialBankGerm A x) : Prop :=
  ∀ s : Set M, h.IsOn s → g.IsOn s

/-- A centered side which locally lies in the coarser region selects
exactly one of the actual coarse banks in any window about its center. -/
public theorem existsUnique_isOn_bank_of_refinement (g : MaterialBankGerm B x)
    {y : M} {J : Type*} (C : MaterialFaceLocalBanks A y J) (hx : x ∈ C.window)
    (hA : g.IsOn A) : ∃! j : J, g.IsOn (C.bank j) := by
  have hUniq {i j : J} (hi : g.IsOn (C.bank i)) (hj : g.IsOn (C.bank j)) : i = j := by
    by_contra h
    exact g.not_isOn_empty (isOn_mono (isOn_inter_iff.mpr ⟨hi,hj⟩)
      (disjoint_iff_inter_eq_empty.mp (C.disjoint_bank h)).subset)
  suffices ∃ j : J, g.IsOn (C.bank j) by
    obtain ⟨j,hj⟩ := this
    exact ⟨j,hj,fun _ hi ↦ hUniq hi hj⟩
  induction g using Quotient.inductionOn with
  | _ representative =>
    obtain ⟨ι,D,i,hi⟩ := representative.property
    change ∀ᶠ z in 𝓝 x, z ∈ representative.val → z ∈ A at hA
    obtain ⟨W,hW,hWo,hxW⟩ := eventually_nhds_iff.mp hA
    obtain ⟨V,hVo,hxV,hVS,hConn⟩ := D.shrink (C.window ∩ W) (C.isOpen_window.inter hWo) ⟨hx,hxW⟩
    have hSub : V ∩ D.banks.bank i ⊆ C.window ∩ A := fun z hz ↦
      ⟨(hVS hz.1).1.1,hW z (hVS hz.1).1.2 (hi.symm ▸ hz.2)⟩
    obtain ⟨z,hz⟩ := (hConn i).nonempty
    obtain ⟨j,hj⟩ := mem_iUnion.mp (C.union_bank.symm ▸ hSub hz)
    have hBank := (hConn i).isPreconnected.subset_connectedComponentIn hz hSub
    rw [C.connectedComponentIn_window_eq_bank j hj] at hBank
    refine ⟨j,?_⟩
    change ∀ᶠ z in 𝓝 x, z ∈ representative.val → z ∈ C.bank j
    filter_upwards [hVo.mem_nhds hxV] with z hz hr
    exact hBank ⟨hz,hi ▸ hr⟩

/-- The coarse germ is uniquely determined, independently of the chosen
actual coarse bank chart. -/
public theorem existsUnique_coarse_germ (g : MaterialBankGerm B x)
    {ι : Type} (C : MaterialCenteredBankFamily A x ι) (hA : g.IsOn A) :
    ∃! h : MaterialBankGerm A x, g.Refines h := by
  obtain ⟨i,hi,hOnly⟩ := g.existsUnique_isOn_bank_of_refinement C.banks C.banks.mem_window hA
  refine ⟨ofBank C i,?_,?_⟩
  · intro s hs
    obtain ⟨W,hW,hWo,hxW⟩ := eventually_nhds_iff.mp ((isOn_ofBank_iff C i).mp hs)
    exact isOn_mono ((isOn_inter_nhds_iff (hWo.mem_nhds hxW)).mpr hi) (fun z hz ↦ hW z hz.2 hz.1)
  · intro h hh
    obtain ⟨j,hj,_⟩ := h.existsUnique_isOn_bank C.banks C.banks.mem_window
    rw [h.eq_of_isOn_centered_bank C j hj, hOnly j (hh _ hj)]

/-- In a window where the material regions agree, refinement cannot
identify two different finer sides. -/
public theorem eq_of_refines_of_eventuallyEq {g₁ g₂ : MaterialBankGerm B x}
    {h : MaterialBankGerm A x} (h₁ : g₁.Refines h) (h₂ : g₂.Refines h)
    (hEq : A =ᶠ[𝓝 x] B) : g₁ = g₂ := by
  induction g₁ using Quotient.inductionOn with
  | _ representative =>
    rcases representative with ⟨s,⟨ι,C,i,rfl⟩⟩
    have hB : h.IsOn B := by
      obtain ⟨W,hW,hWo,hxW⟩ := eventually_nhds_iff.mp hEq
      exact isOn_mono ((isOn_inter_nhds_iff (hWo.mem_nhds hxW)).mpr h.isOn_face)
        (fun z hz ↦ (iff_of_eq (hW z hz.2)).mp hz.1)
    obtain ⟨j,hj,_⟩ := h.existsUnique_isOn_bank_of_refinement C.banks C.banks.mem_window hB
    have hi : ofBank C i = ofBank C j := (ofBank C i).eq_of_isOn_centered_bank C j (h₁ _ hj)
    exact hi.trans (g₂.eq_of_isOn_centered_bank C j (h₂ _ hj)).symm

end MaterialBankGerm

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] {A B : Set M}

/-- Forget the extra incisions in `B`. The material point is unchanged,
and the bank becomes the unique actual encompassing side of `A`. -/
@[expose] public noncomputable def forgetCuts (hBA : B ⊆ A)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (p : MaterialCutOpen B) : MaterialCutOpen A := by
  have h : ∃ g : MaterialBankGerm A p.project.val, p.side.Refines g := by
    obtain ⟨ι,⟨C⟩⟩ := hLocal p.project
    exact (p.side.existsUnique_coarse_germ C (MaterialBankGerm.isOn_mono p.side.isOn_face hBA)).exists
  exact ⟨inclusion (closure_mono hBA) p.project, Classical.choose h⟩

@[simp] public theorem forgetCuts_project_val (hBA : B ⊆ A)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (p : MaterialCutOpen B) : (forgetCuts hBA hLocal p).project.val = p.project.val := by
  rfl

/-- Compare the actual subsets represented by the two banks. -/
public theorem forgetCuts_refines (hBA : B ⊆ A)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (p : MaterialCutOpen B) : p.side.Refines (forgetCuts hBA hLocal p).side :=
  Classical.choose_spec _

/-- Any coarse chart containing the point reads exactly the same bank
from the finer lift and from its image under forgetting cuts. -/
public theorem forgetCuts_isOn_bank_iff (hBA : B ⊆ A)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (p : MaterialCutOpen B) {y : M} {ι : Type} (C : MaterialFaceLocalBanks A y ι)
    (hx : p.project.val ∈ C.window) (i : ι) :
    (forgetCuts hBA hLocal p).side.IsOn (C.bank i) ↔ p.side.IsOn (C.bank i) := by
  refine ⟨forgetCuts_refines hBA hLocal p _,fun h ↦ ?_⟩
  have hCenter : (forgetCuts hBA hLocal p).project.val ∈ C.window :=
    (forgetCuts_project_val hBA hLocal p).symm ▸ hx
  obtain ⟨j,hj,_⟩ := (forgetCuts hBA hLocal p).side.existsUnique_isOn_bank C hCenter
  obtain ⟨k,_,hOnly⟩ := p.side.existsUnique_isOn_bank_of_refinement C hx
    (MaterialBankGerm.isOn_mono p.side.isOn_face hBA)
  exact (hOnly j (forgetCuts_refines hBA hLocal p _ hj)).trans (hOnly i h).symm ▸ hj

/-- Forgetting the additional cuts is continuous for the actual
side-germ topologies. In particular it carries closed shore limits to
limits on the very same physical edge. -/
public theorem continuous_forgetCuts (hBA : B ⊆ A)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι)) :
    Continuous (forgetCuts hBA hLocal) := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_lifts.mpr
  intro p hp
  obtain ⟨W,S,hW,hS,hWS,hSub⟩ := isOpen_iff_lifts.mp hU (forgetCuts hBA hLocal p) hp
  obtain ⟨ι,⟨C⟩⟩ := hLocal p.project
  let q := forgetCuts hBA hLocal p
  obtain ⟨i,hi,_⟩ := q.side.existsUnique_isOn_bank C.banks
    (by simpa only [q,forgetCuts_project_val] using C.banks.mem_window)
  have hEq := q.side.eq_of_isOn_centered_bank C i hi
  have hOn : (MaterialBankGerm.ofBank C i).IsOn S := hEq ▸ hWS.2
  obtain ⟨V,hVS,hVo,hxV⟩ := eventually_nhds_iff.mp ((MaterialBankGerm.isOn_ofBank_iff C i).mp hOn)
  refine ⟨W ∩ V ∩ C.banks.window,C.banks.bank i,(hW.inter hVo).inter C.banks.isOpen_window,
    C.banks.open_bank i,⟨⟨⟨(forgetCuts_project_val hBA hLocal p) ▸ hWS.1,hxV⟩,
      C.banks.mem_window⟩,forgetCuts_refines hBA hLocal p _ hi⟩,?_⟩
  · rintro w ⟨⟨⟨hw,hv⟩,hc⟩,hb⟩
    have hb' := (forgetCuts_isOn_bank_iff hBA hLocal w C.banks hc i).mpr hb
    have hv' : (forgetCuts hBA hLocal w).project.val ∈ V := (forgetCuts_project_val hBA hLocal w).symm ▸ hv
    exact hSub ⟨(forgetCuts_project_val hBA hLocal w).symm ▸ hw,
      MaterialBankGerm.isOn_mono ((MaterialBankGerm.isOn_inter_nhds_iff (hVo.mem_nhds hv')).mpr hb')
        (fun z hz ↦ hVS z hz.2 hz.1)⟩

/-- At points where the two actual open regions agree locally, the
comparison is injective on the physical fiber. -/
public theorem forgetCuts_eq_iff_of_eventuallyEq (hBA : B ⊆ A)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (p q : MaterialCutOpen B) (hEq : A =ᶠ[𝓝 p.project.val] B) :
    forgetCuts hBA hLocal p = forgetCuts hBA hLocal q ↔ p = q := by
  refine ⟨fun h ↦ ?_,congrArg (forgetCuts hBA hLocal)⟩
  have hpq : p.project = q.project := Subtype.ext
    (congrArg (fun z : MaterialCutOpen A ↦ z.project.val) h)
  rcases p with ⟨x,g⟩
  rcases q with ⟨y,k⟩
  change x = y at hpq
  subst y
  have hr : g.Refines (forgetCuts hBA hLocal ⟨x,g⟩).side := forgetCuts_refines hBA hLocal ⟨x,g⟩
  let c₁ : MaterialBankGerm A x.val := (forgetCuts hBA hLocal ⟨x,g⟩).side
  let c₂ : MaterialBankGerm A x.val := (forgetCuts hBA hLocal ⟨x,k⟩).side
  change MaterialCutOpen.mk (inclusion (closure_mono hBA) x) c₁ =
    MaterialCutOpen.mk (inclusion (closure_mono hBA) x) c₂ at h
  have hc : c₁ = c₂ := eq_of_heq (MaterialCutOpen.mk.inj h).2
  have hs : k.Refines (forgetCuts hBA hLocal ⟨x,g⟩).side := by
    change k.Refines c₁
    rw [hc]
    exact forgetCuts_refines hBA hLocal ⟨x,k⟩
  rw [MaterialBankGerm.eq_of_refines_of_eventuallyEq hr hs hEq]

/-- The comparison reaches every actual coarse point if the fine open
region is dense in the coarse region and its cut-open space is compact.
In particular, boundary fibers are allowed to merge. -/
public theorem surjective_forgetCuts [T2Space M] [LocallyConnectedSpace M]
    [CompactSpace (MaterialCutOpen B)] (hA : IsOpen A) (hB : IsOpen B) (hBA : B ⊆ A)
    (hDense : A ⊆ closure B)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι)) :
    Surjective (forgetCuts hBA hLocal) := by
  let : T2Space (MaterialCutOpen A) := t2Space
  let f := forgetCuts hBA hLocal
  have hClosed : IsClosed (range f) := isCompact_range (continuous_forgetCuts hBA hLocal) |>.isClosed
  suffices hr : range (ofInterior hA) ⊆ range f by
    have ho : closure (range (ofInterior hA)) = univ := denseRange_ofInterior hA |>.closure_range
    exact fun y ↦ (closure_minimal hr hClosed) (ho.symm ▸ mem_univ y)
  rintro _ ⟨x,rfl⟩
  apply hClosed.closure_subset
  apply mem_closure_iff.mpr
  intro U hU hxu
  obtain ⟨W,S,hW,hS,hX,hSub⟩ := isOpen_iff_lifts.mp hU _ hxu
  have hx : x.val ∈ W ∩ S := (ofInterior_mem_lift_iff hA hS).mp hX
  obtain ⟨z,hz,hzB⟩ := mem_closure_iff.mp (hDense x.property) _ (hW.inter hS) hx
  have hRange : f (ofInterior hB ⟨z,hzB⟩) = ofInterior hA ⟨z,hBA hzB⟩ := by
    obtain ⟨w,hw⟩ := (show f (ofInterior hB ⟨z,hzB⟩) ∈ range (ofInterior hA) from
      (range_ofInterior hA).symm ▸ hBA hzB)
    have hwz : w = (⟨z,hBA hzB⟩ : A) := Subtype.ext (congrArg (fun a : MaterialCutOpen A ↦ a.project.val) hw)
    exact hwz ▸ hw.symm
  refine ⟨ofInterior hA ⟨z,hBA hzB⟩, hSub ((ofInterior_mem_lift_iff hA hS).mpr hz),?_⟩
  exact ⟨_,hRange⟩

/-- The comparison restricted to points whose projections are on the
coarse physical frontier maps onto the entire coarse cut-open boundary. -/
public theorem surjective_forgetCuts_boundary [T2Space M] [LocallyConnectedSpace M]
    [CompactSpace (MaterialCutOpen B)] (hA : IsOpen A) (hB : IsOpen B) (hBA : B ⊆ A)
    (hDense : A ⊆ closure B)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (q : ↥(boundary A)) : ∃ p : ↥(boundary B), forgetCuts hBA hLocal p.val = q.val := by
  obtain ⟨p,hp⟩ := surjective_forgetCuts hA hB hBA hDense hLocal q.val
  refine ⟨⟨p,?_⟩,hp⟩
  have hProj : p.project.val = q.val.project.val :=
    congrArg (fun z : MaterialCutOpen A ↦ z.project.val) hp
  have hq : q.val.project.val ∈ frontier A := q.property
  have hnA : q.val.project.val ∉ A := (hA.frontier_eq ▸ hq).2
  change p.project.val ∈ frontier B
  rw [hB.frontier_eq]
  exact ⟨p.project.property, fun h ↦ hnA (hProj ▸ hBA h)⟩

end MaterialCutOpen

end LeanGeometry.Ilmanen1995
