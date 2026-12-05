module

public import LeanGeometry.Ilmanen1995.OldSlitSpliceEndpointGerms
public import LeanGeometry.Ilmanen1995.MaterialBoundaryShoreExtensions
public import LeanGeometry.Ilmanen1995.MaterialCutOpenRefinement

/-! # Closed old-and-new port pairs and the actual encompassing bank -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

namespace MaterialBankGerm

/-- A coarse germ that is already on the finer domain can have only one
refinement, even when the domains differ in other sectors at its center. -/
public theorem eq_of_refines_of_coarse_isOn_fine
    {M : Type*} [TopologicalSpace M] {A B : Set M} {x : M}
    {g₁ g₂ : MaterialBankGerm B x} {h : MaterialBankGerm A x}
    (h₁ : g₁.Refines h) (h₂ : g₂.Refines h) (hB : h.IsOn B) : g₁ = g₂ := by
  induction g₁ using Quotient.inductionOn with
  | _ g =>
    rcases g with ⟨s,⟨ι,C,i,rfl⟩⟩
    obtain ⟨j,hj,_⟩ := h.existsUnique_isOn_bank_of_refinement C.banks C.banks.mem_window hB
    exact ((ofBank C i).eq_of_isOn_centered_bank C j (h₁ _ hj)).trans
      (g₂.eq_of_isOn_centered_bank C j (h₂ _ hj)).symm

end MaterialBankGerm

namespace MaterialCutOpen

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

/-- Over any unchanged coarse branch, the actual comparison is
one-to-one on the lift fiber. Other branches at the same vertex may split. -/
public theorem forgetCuts_eq_iff_of_coarse_on_unchanged_set
    {M : Type*} [TopologicalSpace M] {A B S : Set M} (hSub : B ⊆ A)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (p q : MaterialCutOpen B) (hOn : (forgetCuts hSub hLocal p).side.IsOn S)
    (hSame : S ∩ A ⊆ B) :
    forgetCuts hSub hLocal p = forgetCuts hSub hLocal q ↔ p = q := by
  refine ⟨fun h ↦ ?_,congrArg (forgetCuts hSub hLocal)⟩
  have hpq : p.project = q.project :=
    Subtype.ext (congrArg (fun z : MaterialCutOpen A ↦ z.project.val) h)
  rcases p with ⟨x,g⟩
  rcases q with ⟨y,k⟩
  change x = y at hpq
  subst y
  let c₁ : MaterialBankGerm A x.val := (forgetCuts hSub hLocal ⟨x,g⟩).side
  let c₂ : MaterialBankGerm A x.val := (forgetCuts hSub hLocal ⟨x,k⟩).side
  change MaterialCutOpen.mk (inclusion (closure_mono hSub) x) c₁ =
    MaterialCutOpen.mk (inclusion (closure_mono hSub) x) c₂ at h
  have hc : c₁ = c₂ := eq_of_heq (MaterialCutOpen.mk.inj h).2
  have hr : g.Refines c₁ := forgetCuts_refines hSub hLocal ⟨x,g⟩
  have hs : k.Refines c₁ := hc.symm ▸ forgetCuts_refines hSub hLocal ⟨x,k⟩
  have hb : c₁.IsOn B :=
    MaterialBankGerm.isOn_mono (MaterialBankGerm.isOn_inter_iff.mpr ⟨hOn,c₁.isOn_face⟩) hSame
  rw [MaterialBankGerm.eq_of_refines_of_coarse_isOn_fine hr hs hb]

/-- At the selected side of an actual old-slit splice chart, each
closed old ray shore pairs with the corresponding closed new shore.
The two resulting successor visits are distinct and become the
same old visit under the canonical comparison. On the lower side,
every unchanged coarse branch is preserved individually. -/
public theorem oldSlitSplice_closed_endpoint_pairing
    {M : Type*} [TopologicalSpace M] [T2Space M] {A B : Set M} {x : ↥(closure B)}
    {ι κ : Type} (C : MaterialCenteredBankFamily B x.val ι)
    (D : MaterialCenteredBankFamily A x.val κ)
    (e : OpenPartialHomeomorph M Plane) {δ : ℝ} (hδ : 0 < δ)
    (hx : x.val ∈ e.source) (hTip : e x.val = 0)
    (hTarget : e.target = slitTJunctionBox δ)
    (hAxis : ∀ q ∈ e.source, (e q).2 = 0 → q ∉ A)
    (hUpper : ∀ q ∈ e.source, 0 < (e q).2 → q ∈ A)
    (hPost : ∀ q ∈ e.source, 0 < (e q).2 → (q ∈ B ↔ (e q).1 ≠ 0))
    (hLower : ∀ q ∈ e.source, (e q).2 < 0 → (q ∈ B ↔ q ∈ A))
    (hSub : B ⊆ A)
    (hLocal : ∀ z : ↥(closure B), ∃ τ : Type, Nonempty (MaterialCenteredBankFamily A z.val τ)) :
    let Old := e.symm '' (Ioo (-δ) δ ×ˢ Ioo 0 δ)
    let New (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ Ioo 0 δ)
    let OldRay (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ {0})
    let Lower := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) 0)
    ∀ (o n : Bool → I → MaterialCutOpen B),
      (∀ s, Continuous (o s)) → (∀ s, Continuous (n s)) →
      (∀ s, (o s 0).project.val = x.val ∧ (n s 0).project.val = x.val) →
      (∀ s, ∀ᶠ t : I° in N₀,
        (o s (openUnitParam t)).project.val ∈ OldRay s ∧
        (o s (openUnitParam t)).side.IsOn Old) →
      (∀ s, ∀ᶠ t : I° in N₀, (n s (openUnitParam t)).side.IsOn (New s)) →
      ∃ (c : Bool → MaterialCutOpen B) (old : MaterialCutOpen A),
        Injective c ∧ (∀ s, (c s).project.val = x.val ∧ o s 0 = c s ∧ n s 0 = c s ∧
          forgetCuts hSub hLocal (c s) = old) ∧ old.side.IsOn Old ∧
        ∀ p q : MaterialCutOpen B, (forgetCuts hSub hLocal p).side.IsOn Lower →
          (forgetCuts hSub hLocal p = forgetCuts hSub hLocal q ↔ p = q) := by
  intro Old New OldRay Lower o n ho hn hCenter hOnO hOnN
  let : T2Space (MaterialCutOpen B) := t2Space
  let : NeBot N₀ := materialShoreOutgoingFilter_neBot
  obtain ⟨g,hg,hNew,hLimit⟩ := oldSlitSplice_paired_endpoint_limits e C hδ hx hTip hTarget
    hAxis hUpper hPost hSub
  let c (s : Bool) : MaterialCutOpen B := ⟨x,g s⟩
  have hParam : Tendsto openUnitParam N₀ (𝓝 (0 : I)) := tendsto_subtype_rng.mpr tendsto_comap
  have hMatches (s : Bool) : o s 0 = c s ∧ n s 0 = c s := by
    have hO := ((ho s).tendsto (0 : I)).comp hParam
    have hN := ((hn s).tendsto (0 : I)).comp hParam
    have hOP : Tendsto (fun t ↦ (o s (openUnitParam t)).project.val) N₀ (𝓝 x.val) :=
      (hCenter s).1 ▸ (continuous_subtype_val.comp continuous_project).continuousAt.tendsto.comp hO
    have hNP : Tendsto (fun t ↦ (n s (openUnitParam t)).project.val) N₀ (𝓝 x.val) :=
      (hCenter s).2 ▸ (continuous_subtype_val.comp continuous_project).continuousAt.tendsto.comp hN
    obtain ⟨hOL,hNL⟩ := hLimit s (fun t ↦ o s (openUnitParam t)) (fun t ↦ n s (openUnitParam t))
      hOP hNP (hOnO s) (hOnN s)
    exact ⟨tendsto_nhds_unique hO hOL,tendsto_nhds_unique hN hNL⟩
  let xA : ↥(closure A) := ⟨x.val,closure_mono hSub x.property⟩
  let P := Ioo (-δ) δ ×ˢ Ioo 0 δ
  have hPT : P ⊆ e.target := hTarget ▸
    prod_mono Subset.rfl (fun _ h ↦ ⟨(neg_neg_of_pos hδ).trans h.1,h.2⟩)
  have hCl : x.val ∈ closure Old := by
    have h0 : (0 : Plane) ∈ e.target := hTip ▸ e.map_source hx
    have he : e.symm 0 = x.val := hTip ▸ e.left_inv hx
    rw [← he]
    apply mem_closure_image (e.symm.continuousAt h0)
    change (0 : Plane) ∈ closure P
    rw [closure_prod_eq,closure_Ioo (neg_lt_self hδ).ne,closure_Ioo hδ.ne]
    exact ⟨⟨(neg_neg_of_pos hδ).le,hδ.le⟩,le_rfl,hδ.le⟩
  have hPA : Old ⊆ e.source ∩ A := by
    rintro _ ⟨w,hw,rfl⟩
    have hS := e.map_target (hPT hw)
    refine ⟨hS,hUpper _ hS ?_⟩
    rw [e.right_inv (hPT hw)]
    exact hw.2.1
  obtain ⟨hOldComp,_,hNewSub,_,_,_⟩ :=
    oldSlitSplice_local_shore_pairing e hδ hTarget hAxis hUpper hPost hSub
  obtain ⟨b,hBank,_,_⟩ := existsUnique_convex_component_endpoint.{_,0} xA D e.symm
    ((convex_Ioo _ _).prod (convex_Ioo _ _)) hPT hx hCl hPA hOldComp
  let old : MaterialCutOpen A := ⟨xA,b⟩
  have hForget (s : Bool) : forgetCuts hSub hLocal (c s) = old := by
    obtain ⟨i,hi,_⟩ := b.existsUnique_isOn_bank D.banks D.banks.mem_window
    have he := b.eq_of_isOn_centered_bank D i hi
    have hEventually : ∀ᶠ q in 𝓝 x.val, q ∈ Old → q ∈ D.banks.bank i := by
      have hOldSmall := MaterialOpenChart.exists_connected_window_inter_image_convex
        e.symm ((convex_Ioo _ _).prod (convex_Ioo _ _)) hPT (e.map_source hx)
        (by simpa only [e.left_inv hx] using hCl) D.banks.isOpen_window
        (by simpa only [e.left_inv hx] using D.banks.mem_window)
      obtain ⟨W,hW,hxW,hSubW,hConn⟩ := hOldSmall
      have hBankSub : W ∩ Old ⊆ D.banks.window ∩ A :=
        inter_subset_inter hSubW (hPA.trans inter_subset_right)
      obtain ⟨q,hq⟩ := hConn.nonempty
      obtain ⟨j,hj⟩ := mem_iUnion.mp (D.banks.union_bank.symm ▸ hBankSub hq)
      have hTo := hConn.isPreconnected.subset_connectedComponentIn hq hBankSub
      rw [D.banks.connectedComponentIn_window_eq_bank j hj] at hTo
      have hEv : ∀ᶠ q in 𝓝 x.val, q ∈ Old → q ∈ D.banks.bank j :=
        (hW.eventually_mem (e.left_inv hx ▸ hxW)).mono fun _ hxQ hxO ↦ hTo ⟨hxQ,hxO⟩
      have hJ := MaterialBankGerm.isOn_of_eventually_subset hBank hEv
      obtain ⟨k,_,hUnique⟩ := b.existsUnique_isOn_bank D.banks D.banks.mem_window
      exact ((hUnique j hJ).trans (hUnique i hi).symm) ▸ hEv
    have hFine := MaterialBankGerm.isOn_of_eventually_subset
      (MaterialBankGerm.isOn_mono (hNew s) (hNewSub s)) hEventually
    have hcoarse := (forgetCuts_isOn_bank_iff hSub hLocal (c s) D.banks D.banks.mem_window i).mpr hFine
    have hc := (forgetCuts hSub hLocal (c s)).side.eq_of_isOn_centered_bank D i hcoarse
    exact congrArg (MaterialCutOpen.mk xA) (hc.trans he.symm)
  refine ⟨c,old,fun s t h ↦ hg (eq_of_heq (MaterialCutOpen.mk.inj h).2),
    fun s ↦ ⟨rfl,(hMatches s).1,(hMatches s).2,hForget s⟩,hBank,?_⟩
  intro p q hOn
  apply forgetCuts_eq_iff_of_coarse_on_unchanged_set hSub hLocal p q hOn
  rintro _ ⟨⟨w,hw,rfl⟩,hA⟩
  have hwT : w ∈ e.target := hTarget ▸
    ⟨hw.1,hw.2.1,hw.2.2.trans hδ⟩
  apply (hLower _ (e.map_target hwT) ?_).mpr hA
  rw [e.right_inv hwT]
  exact hw.2.2

end MaterialCutOpen

end LeanGeometry.Ilmanen1995
