module

public import LeanGeometry.Ilmanen1995.MaterialOldSlitSpliceBanks
public import LeanGeometry.Ilmanen1995.MaterialConvexBankLift

/-! # Actual cut-open limits on the selected side of an old slit -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

variable {M : Type*} [TopologicalSpace M]

/-- A genuine connected component of a material window determines exactly
one centered germ when it has small connected restrictions and reaches
the center. The given centered family can use unrelated labels or a
different chart. -/
public theorem MaterialBankGerm.existsUnique_isOn_connected_window_component
    {A W P : Set M} {x : M} {ι : Type} (C : MaterialCenteredBankFamily A x ι)
    (hW : IsOpen W) (hxW : x ∈ W) (hxP : x ∈ closure P) (hPA : P ⊆ W ∩ A)
    (hComp : ∀ q ∈ P, connectedComponentIn (W ∩ A) q = P)
    (hSmall : ∀ V : Set M, IsOpen V → x ∈ V →
      ∃ R : Set M, IsOpen R ∧ x ∈ R ∧ R ⊆ V ∧ IsConnected (R ∩ P)) :
    ∃! g : MaterialBankGerm A x, g.IsOn P := by
  obtain ⟨R,hR,hxR,hRS,hConn⟩ :=
    hSmall C.banks.window C.banks.isOpen_window C.banks.mem_window
  have hSub : R ∩ P ⊆ C.banks.window ∩ A :=
    inter_subset_inter hRS (hPA.trans inter_subset_right)
  obtain ⟨z,hz⟩ := hConn.nonempty
  obtain ⟨i,hi⟩ := mem_iUnion.mp (C.banks.union_bank.symm ▸ hSub hz)
  have hTo := hConn.isPreconnected.subset_connectedComponentIn hz hSub
  rw [C.banks.connectedComponentIn_window_eq_bank i hi] at hTo
  have hE : ∀ᶠ w in 𝓝 x, w ∈ P → w ∈ C.banks.bank i :=
    (hR.eventually_mem hxR).mono fun _ hw h ↦ hTo ⟨hw,h⟩
  obtain ⟨V,hV,hxV,hVS,hVC⟩ := C.shrink W hW hxW
  have hBankA : C.banks.bank i ⊆ A :=
    (subset_iUnion C.banks.bank i).trans (C.banks.union_bank.symm ▸ inter_subset_right)
  have hVPA : V ∩ C.banks.bank i ⊆ W ∩ A :=
    inter_subset_inter (hVS.trans inter_subset_left) hBankA
  obtain ⟨w,hwP,hwV,hwE⟩ :=
    ((mem_closure_iff_frequently.mp hxP).and_eventually ((hV.eventually_mem hxV).and hE)).exists
  have hFrom := (hVC i).isPreconnected.subset_connectedComponentIn
    (show w ∈ V ∩ C.banks.bank i from ⟨hwV,hwE hwP⟩) hVPA
  rw [hComp w hwP] at hFrom
  let g := ofBank C i
  have hg : g.IsOn P := (isOn_ofBank_iff C i).mpr
    ((hV.eventually_mem hxV).mono fun _ hz h ↦ hFrom ⟨hz,h⟩)
  exact ⟨g,hg,fun a ha ↦ a.eq_of_isOn_centered_bank C i (isOn_of_eventually_subset ha hE)⟩

/-- A convex material bank of the actual window component supplies the
unique cut-open endpoint, and lifts staying on it converge to that
endpoint. This applies under any full centered chart of the actual face. -/
public theorem MaterialCutOpen.existsUnique_convex_component_endpoint
    {A : Set M} (x : ↥(closure A)) {ι : Type}
    (C : MaterialCenteredBankFamily A x.val ι)
    (e : OpenPartialHomeomorph (ℝ × ℝ) M) {P : Set (ℝ × ℝ)}
    (hP : Convex ℝ P) (hPT : P ⊆ e.source) (hx : x.val ∈ e.target)
    (hxP : x.val ∈ closure (e '' P))
    (hPA : e '' P ⊆ e.target ∩ A)
    (hComp : ∀ q ∈ e '' P, connectedComponentIn (e.target ∩ A) q = e '' P) :
    ∃ g : MaterialBankGerm A x.val, g.IsOn (e '' P) ∧
      (∀ k : MaterialBankGerm A x.val, k.IsOn (e '' P) → k = g) ∧
      ∀ {J : Type*} {l : Filter J} (u : J → MaterialCutOpen A),
        Tendsto (fun t ↦ (u t).project.val) l (𝓝 x.val) →
        (∀ᶠ t in l, (u t).side.IsOn (e '' P)) →
        Tendsto u l (𝓝 (⟨x,g⟩ : MaterialCutOpen A)) := by
  have hSmall (V : Set M) (hV : IsOpen V) (hxV : x.val ∈ V) :
      ∃ R : Set M, IsOpen R ∧ x.val ∈ R ∧ R ⊆ V ∧ IsConnected (R ∩ e '' P) := by
    have he := e.right_inv hx
    obtain ⟨R,hR,hxR,hRV,hCon⟩ := MaterialOpenChart.exists_connected_window_inter_image_convex
      e hP hPT (e.map_target hx) (he.symm ▸ hxP) hV (he.symm ▸ hxV)
    exact ⟨R,hR,he ▸ hxR,hRV,hCon⟩
  obtain ⟨g,hg,hUnique⟩ := MaterialBankGerm.existsUnique_isOn_connected_window_component
    C e.open_target hx hxP hPA hComp hSmall
  obtain ⟨i,hi,_⟩ := g.existsUnique_isOn_bank C.banks C.banks.mem_window
  have hEq : g = MaterialBankGerm.ofBank C i := g.eq_of_isOn_centered_bank C i hi
  refine ⟨g,hg,hUnique,?_⟩
  intro J l u hProj hOn
  rw [hEq]
  apply MaterialCutOpen.tendsto_of_eventually_on_centered_bank x C i (tendsto_subtype_rng.mpr hProj)
  have hTr : ∀ᶠ z in 𝓝 x.val, z ∈ e '' P → z ∈ C.banks.bank i := by
    obtain ⟨R,hR,hxR,hRS,hRC⟩ :=
      hSmall C.banks.window C.banks.isOpen_window C.banks.mem_window
    have hSub : R ∩ e '' P ⊆ C.banks.window ∩ A :=
      inter_subset_inter hRS (hPA.trans inter_subset_right)
    obtain ⟨z,hz⟩ := hRC.nonempty
    obtain ⟨j,hj⟩ := mem_iUnion.mp (C.banks.union_bank.symm ▸ hSub hz)
    have hTo := hRC.isPreconnected.subset_connectedComponentIn hz hSub
    rw [C.banks.connectedComponentIn_window_eq_bank j hj] at hTo
    have hEj : ∀ᶠ z in 𝓝 x.val, z ∈ e '' P → z ∈ C.banks.bank j :=
      (hR.eventually_mem hxR).mono fun _ hz h ↦ hTo ⟨hz,h⟩
    obtain ⟨k,_,hk⟩ := g.existsUnique_isOn_bank C.banks C.banks.mem_window
    have hjI : j = i := (hk j (MaterialBankGerm.isOn_of_eventually_subset hg hEj)).trans (hk i hi).symm
    exact hjI ▸ hEj
  obtain ⟨V,hVsub,hV,hxV⟩ := eventually_nhds_iff.mp hTr
  have hVpre : IsOpen (Subtype.val ⁻¹' V : Set ↥(closure A)) := hV.preimage continuous_subtype_val
  have hNear : ∀ᶠ t in l, (u t).project.val ∈ V :=
    (tendsto_subtype_rng.mpr hProj : Tendsto (MaterialCutOpen.project ∘ u) l (𝓝 x)).eventually
      (hVpre.mem_nhds hxV)
  filter_upwards [hNear,hOn] with t ht hs
  exact MaterialBankGerm.isOn_mono
    ((MaterialBankGerm.isOn_inter_nhds_iff (hV.mem_nhds ht)).mpr hs)
    (fun z hz ↦ hVsub z hz.2 hz.1)

local notation "Plane" => ℝ × ℝ

/-- The two actual successor banks over an old-slit contact select
distinct center germs of the full cut-open domain. An old-ray lift
on the selected upper shore and a slit lift on the matching signed
shore converge to the same center germ. -/
public theorem MaterialCutOpen.oldSlitSplice_paired_endpoint_limits
    (e : OpenPartialHomeomorph M Plane) {A B : Set M} {x : ↥(closure B)} {ι : Type}
    (C : MaterialCenteredBankFamily B x.val ι)
    {δ : ℝ} (hδ : 0 < δ) (hx : x.val ∈ e.source) (hTip : e x.val = 0)
    (hTarget : e.target = slitTJunctionBox δ)
    (hAxis : ∀ q ∈ e.source, (e q).2 = 0 → q ∉ A)
    (hUpper : ∀ q ∈ e.source, 0 < (e q).2 → q ∈ A)
    (hPost : ∀ q ∈ e.source, 0 < (e q).2 → (q ∈ B ↔ (e q).1 ≠ 0))
    (hBA : B ⊆ A) :
    let Old := e.symm '' (Ioo (-δ) δ ×ˢ Ioo 0 δ)
    let New (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ Ioo 0 δ)
    let OldRay (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ {0})
    ∃ g : Bool → MaterialBankGerm B x.val, Injective g ∧
      (∀ s, (g s).IsOn (New s)) ∧
      ∀ (s : Bool) {J K : Type*} {l : Filter J} {m : Filter K}
        (u : J → MaterialCutOpen B) (v : K → MaterialCutOpen B),
        Tendsto (fun t ↦ (u t).project.val) l (𝓝 x.val) →
        Tendsto (fun t ↦ (v t).project.val) m (𝓝 x.val) →
        (∀ᶠ t in l, (u t).project.val ∈ OldRay s ∧ (u t).side.IsOn Old) →
        (∀ᶠ t in m, (v t).side.IsOn (New s)) →
        Tendsto u l (𝓝 (⟨x,g s⟩ : MaterialCutOpen B)) ∧
        Tendsto v m (𝓝 (⟨x,g s⟩ : MaterialCutOpen B)) := by
  intro Old New OldRay
  let P (s : Bool) := rectangularChartHalf δ s ×ˢ Ioo 0 δ
  have hBox : e.target = Ioo (-δ) δ ×ˢ Ioo (-δ) δ := hTarget
  have hS (s : Bool) : rectangularChartHalf δ s ⊆ Ioo (-δ) δ := by
    cases s
    · exact fun _ h ↦ ⟨h.1,h.2.trans hδ⟩
    · exact fun _ h ↦ ⟨(neg_neg_of_pos hδ).trans h.1,h.2⟩
  have hPT (s : Bool) : P s ⊆ e.target := by
    rw [hBox]
    exact prod_mono (hS s) (fun _ h ↦ ⟨(neg_neg_of_pos hδ).trans h.1,h.2⟩)
  have hPoly (s : Bool) : Convex ℝ (P s) := by
    cases s <;> exact (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hTip' : e.symm 0 = x.val := hTip ▸ e.left_inv hx
  have h0 : (0 : Plane) ∈ e.target := hTip ▸ e.map_source hx
  have hCl (s : Bool) : x.val ∈ closure (New s) := by
    rw [← hTip']
    apply mem_closure_image (e.symm.continuousAt h0)
    rw [closure_prod_eq,closure_Ioo hδ.ne]
    refine ⟨?_,⟨le_rfl,hδ.le⟩⟩
    cases s
    · change (0 : ℝ) ∈ closure (Ioo (-δ) 0)
      rw [closure_Ioo (neg_neg_of_pos hδ).ne]
      exact ⟨neg_nonpos.mpr hδ.le,le_rfl⟩
    · change (0 : ℝ) ∈ closure (Ioo 0 δ)
      rw [closure_Ioo hδ.ne]
      exact ⟨le_rfl,hδ.le⟩
  have hSub (s : Bool) : New s ⊆ e.source ∩ B := by
    rintro _ ⟨z,hz,rfl⟩
    have hSrc := e.map_target (hPT s hz)
    refine ⟨hSrc,?_⟩
    have hUp : 0 < (e (e.symm z)).2 := by rw [e.right_inv (hPT s hz)]; exact hz.2.1
    apply (hPost _ hSrc hUp).mpr
    rw [e.right_inv (hPT s hz)]
    cases s
    · exact ne_of_lt (show z.1 ∈ Ioo (-δ) 0 from hz.1).2
    · exact ne_of_gt (show z.1 ∈ Ioo 0 δ from hz.1).1
  have hComp := (oldSlitSplice_local_shore_pairing e hδ hTarget hAxis hUpper hPost hBA).2.1
  choose g hOn hUniq hLim using fun s ↦ existsUnique_convex_component_endpoint
    x C e.symm (hPoly s) (hPT s) hx (hCl s) (hSub s) (hComp s)
  have hDis := (rectangularChart_quadrants e hδ hBox).2.1
  have hg : Injective g := by
    intro s t hs
    by_contra hn
    have hBoth := MaterialBankGerm.isOn_inter_iff.mpr ⟨hOn s,hs.symm ▸ hOn t⟩
    have hEmpty : New s ∩ New t = ∅ :=
      (hDis (fun he : (s,true) = (t,true) ↦ hn (congrArg Prod.fst he))).inter_eq
    exact (g s).not_isOn_empty (hEmpty ▸ hBoth)
  refine ⟨g,hg,hOn,?_⟩
  intro s J K l m u v hU hV hu hv
  refine ⟨hLim s u hU ?_,?_⟩
  · obtain ⟨_,_,hRead,_⟩ := rectangularChart_rays_border_quadrants e hδ hBox
    filter_upwards [hu] with t ht
    let q := (u t).project.val
    have hq : q ∈ e.source ∧ (e q).1 ∈ rectangularChartHalf δ s ∧ (e q).2 = 0 :=
      Eq.mp (congrArg (fun V : Set M ↦ q ∈ V) (hRead s)) ht.1
    have hOpen : IsOpen (rectangularChartHalf δ s) := by cases s <;> exact isOpen_Ioo
    have hNear : ∀ᶠ z in 𝓝 q, (e z).1 ∈ rectangularChartHalf δ s :=
      (e.continuousAt hq.1).fst.preimage_mem_nhds (hOpen.mem_nhds hq.2.1)
    apply MaterialBankGerm.isOn_of_eventually_subset ht.2
    filter_upwards [hNear] with z hz hOld
    obtain ⟨w,hw,rfl⟩ := hOld
    have hWT : w ∈ e.target := hBox.symm ▸
      ⟨hw.1,(neg_neg_of_pos hδ).trans hw.2.1,hw.2.2⟩
    rw [e.right_inv hWT] at hz
    exact ⟨w,⟨hz,hw.2⟩,rfl⟩
  · obtain ⟨g',h',_,h'Lim⟩ := existsUnique_convex_component_endpoint
      x C e.symm (hPoly s) (hPT s) hx (hCl s) (hSub s) (hComp s)
    have hEq := hUniq s g' h'
    exact hEq ▸ h'Lim v hV hv

namespace MaterialFaceSlitFamily

variable [LocallyConnectedSpace M] {U : Set M} (F : MaterialFaceSlitFamily U)

local notation "I" => Icc (0 : ℝ) 1

/-- At an actual minimizing cut landing in an older material slit,
the two oriented shore limits over that contact are uniquely selected
once the full successor face has centered banks there. Each incoming
old ray and the matching bank of the new slit share the same limit. -/
public theorem exists_earlier_slit_paired_material_endpoint_limits
    (hU : IsOpen U) (f : ConnectedComponents ↥U)
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    {j k : Fin (F.cuts f).length} (hjk : j < k) {x y : ℂ}
    (hDir : (x,y) = (F.cuts f)[k.val] ∨ (y,x) = (F.cuts f)[k.val])
    (hx : x ∈ openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2) :
    let A := connectedComponentIn U (F.representative f).val \
      ⋃ d : {d : Fin (F.cuts f).length // d.val < k.val}, F.path ⟨f,d.val⟩ '' I
    let B := A \ F.path ⟨f,k⟩ '' I
    let a := (F.chart f).symm x
    ∃ (e : OpenPartialHomeomorph M Plane) (δ : ℝ), 0 < δ ∧ a ∈ e.source ∧
      e a = 0 ∧ e.target = slitTJunctionBox δ ∧
      let Old := e.symm '' (Ioo (-δ) δ ×ˢ Ioo 0 δ)
      let New (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ Ioo 0 δ)
      let OldRay (s : Bool) := e.symm '' (rectangularChartHalf δ s ×ˢ {0})
      ∀ {ι : Type} (C : MaterialCenteredBankFamily B a ι),
        ∃ c : Bool → MaterialCutOpen B, Injective c ∧ (∀ s, (c s).project.val = a) ∧
          ∀ (s : Bool) {J K : Type*} {l : Filter J} {m : Filter K}
            (u : J → MaterialCutOpen B) (v : K → MaterialCutOpen B),
            Tendsto (fun t ↦ (u t).project.val) l (𝓝 a) →
            Tendsto (fun t ↦ (v t).project.val) m (𝓝 a) →
            (∀ᶠ t in l, (u t).project.val ∈ OldRay s ∧ (u t).side.IsOn Old) →
            (∀ᶠ t in m, (v t).side.IsOn (New s)) →
            Tendsto u l (𝓝 (c s)) ∧ Tendsto v m (𝓝 (c s)) := by
  intro A B a
  obtain ⟨e,δ,hδ,ha,hTip,hTarget,_,hGeom⟩ :=
    F.exists_material_earlier_slit_splice_chart hU f hMin hjk hDir hx
  have hAxis (q : M) (hq : q ∈ e.source) (h : (e q).2 = 0) : q ∉ A :=
    fun hA ↦ hA.2 (mem_iUnion.mpr ⟨⟨j,hjk⟩,(hGeom q hq).2.2.2.1.mpr h⟩)
  refine ⟨e,δ,hδ,ha,hTip,hTarget,?_⟩
  intro Old New OldRay ι C
  let E := Ioo (0 : ℝ) δ ×ˢ Ioo (0 : ℝ) δ
  have hE : E ⊆ e.target := by
    rw [hTarget]
    exact prod_mono (fun _ h ↦ ⟨(neg_neg_of_pos hδ).trans h.1,h.2⟩)
      (fun _ h ↦ ⟨(neg_neg_of_pos hδ).trans h.1,h.2⟩)
  have ha' : e.symm 0 = a := hTip ▸ e.left_inv ha
  have haB : a ∈ closure B := by
    have hSub : e.symm '' E ⊆ B := by
      rintro _ ⟨z,hz,rfl⟩
      have hZ := e.map_target (hE hz)
      apply ((hGeom _ hZ).2.1 ?_).mpr
      · rw [e.right_inv (hE hz)]
        exact ne_of_gt hz.1.1
      · rw [e.right_inv (hE hz)]
        exact hz.2.1
    apply closure_mono hSub
    rw [← ha']
    apply mem_closure_image (e.symm.continuousAt (hTip ▸ e.map_source ha))
    change (0 : Plane) ∈ closure (Ioo 0 δ ×ˢ Ioo 0 δ)
    rw [closure_prod_eq,closure_Ioo hδ.ne]
    exact ⟨⟨le_rfl,hδ.le⟩,le_rfl,hδ.le⟩
  let aB : ↥(closure B) := ⟨a,haB⟩
  obtain ⟨g,hg,_,hLimit⟩ := MaterialCutOpen.oldSlitSplice_paired_endpoint_limits e (x := aB)
    C hδ ha hTip hTarget hAxis (fun q hq ↦ (hGeom q hq).1)
    (fun q hq ↦ (hGeom q hq).2.1) sdiff_subset
  let c (s : Bool) : MaterialCutOpen B := ⟨aB,g s⟩
  refine ⟨c,?_,fun _ ↦ rfl,hLimit⟩
  intro s t he
  exact hg (eq_of_heq (MaterialCutOpen.mk.inj he).2)

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
