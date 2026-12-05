module

public import LeanGeometry.Ilmanen1995.MaterialSideLiftContinuity
public import LeanGeometry.Ilmanen1995.RegularBallPrefixSpliceBanks
public import LeanGeometry.Ilmanen1995.TransverseCornerCharts
import all LeanGeometry.Ilmanen1995.RegularBallOriginalBankBasis

/-! # Shore matching when one actual material bank splits -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M]

/-- One right half-chart before a slit and its two signed quadrants after
the slit give the prefix and successor centered bank families in the same
window. Each old transverse ray reaches exactly its corresponding bank,
while the inward horizontal ray reaches both banks. -/
public theorem exists_prefixSplice_centered_banks
    (e : OpenPartialHomeomorph M Plane) {A B : Set M} {x : M} {δ : ℝ}
    (hδ : 0 < δ) (hx : x ∈ e.source) (hTip : e x = 0)
    (hTarget : e.target = Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
    (hA : ∀ q ∈ e.source, q ∈ A ↔ 0 < (e q).1)
    (hB : ∀ q ∈ e.source, q ∈ B ↔ 0 < (e q).1 ∧ (e q).2 ≠ 0) :
    ∃ (P : MaterialCenteredBankFamily A x Unit) (Q : MaterialCenteredBankFamily B x Bool),
      P.banks.window = e.source ∧ Q.banks.window = e.source ∧
      P.banks.bank () = e.symm '' (Ioo 0 δ ×ˢ Ioo (-δ) δ) ∧
      (∀ s, Q.banks.bank s = e.symm '' (Ioo 0 δ ×ˢ rectangularChartHalf δ s)) ∧
      (∀ s, Q.banks.bank s ⊆ P.banks.bank ()) ∧
      (∀ s t q, q ∈ e.symm '' ({0} ×ˢ rectangularChartHalf δ s) →
        (q ∈ closure (Q.banks.bank t) ↔ t = s)) ∧
      (∀ s, e.symm '' (Ioo 0 δ ×ˢ {0}) ⊆ closure (Q.banks.bank s)) := by
  have hS : e.source = e.symm '' centeredBox δ := by
    rw [centeredBox,← hTarget,e.symm_image_target_eq_source]
  have hZero : (0 : Plane) ∈ e.target := hTip ▸ e.map_source hx
  have hCenter : e.symm 0 = x := hTip ▸ e.left_inv hx
  have hRect (s : Option Bool) : bankRect δ s ⊆ e.target := by
    rw [hTarget]
    exact bankRect_subset hδ s
  let P' : MaterialFaceLocalBanks A x Unit :=
    ⟨e.source,e.open_source,hx,fun _ ↦ e.symm '' bankRect δ none,
      fun _ ↦ e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) (hRect none),
      fun _ ↦ ((isConnected_Ioo hδ).prod (isConnected_Ioo (neg_lt_self hδ))).image _
        (e.continuousOn_symm.mono (hRect none)),
      fun _ _ hd ↦ (hd (Subsingleton.elim _ _)).elim,by
        rw [iUnion_const]
        ext q
        constructor
        · rintro ⟨z,hz,rfl⟩
          have hs := e.map_target (hRect none hz)
          refine ⟨hs,(hA _ hs).mpr ?_⟩
          rw [e.right_inv (hRect none hz)]
          exact hz.1.1
        · rintro ⟨hs,ha⟩
          have hbox := hTarget ▸ e.map_source hs
          exact ⟨e q,⟨⟨(hA _ hs).mp ha,hbox.1.2⟩,hbox.2⟩,e.left_inv hs⟩⟩
  have hAxis (s : Bool) : bankAxis δ (some s) = rectangularChartHalf δ s := by
    cases s <;> rfl
  have hReadSector (s : Bool) : bankRect δ (some s) = Ioo 0 δ ×ˢ rectangularChartHalf δ s := by
    rw [bankRect,hAxis]
  obtain ⟨hQs,hDis,_⟩ := rectangularChart_quadrants e hδ hTarget
  let Q' : MaterialFaceLocalBanks B x Bool :=
    ⟨e.source,e.open_source,hx,fun s ↦ e.symm '' bankRect δ (some s),
      fun s ↦ (by rw [hReadSector]; exact (hQs (true,s)).1),
      fun s ↦ (by rw [hReadSector]; exact (hQs (true,s)).2),
      fun s t h ↦ (by
        change Disjoint (e.symm '' bankRect δ (some s)) (e.symm '' bankRect δ (some t))
        rw [hReadSector,hReadSector]
        exact hDis (fun he : (true,s) = (true,t) ↦ h (congrArg Prod.snd he))),by
        ext q
        constructor
        · intro h
          obtain ⟨s,z,hz,rfl⟩ := mem_iUnion.mp h
          have hs := e.map_target (hRect (some s) hz)
          refine ⟨hs,(hB _ hs).mpr ?_⟩
          rw [e.right_inv (hRect (some s) hz)]
          refine ⟨hz.1.1,?_⟩
          cases s
          · exact ne_of_lt hz.2.2
          · exact ne_of_gt hz.2.1
        · rintro ⟨hs,hb⟩
          have hbox := hTarget ▸ e.map_source hs
          obtain ⟨hpos,hne⟩ := (hB _ hs).mp hb
          rcases lt_or_gt_of_ne hne with hn | hp
          · exact mem_iUnion.mpr ⟨false,e q,⟨⟨hpos,hbox.1.2⟩,hbox.2.1,hn⟩,e.left_inv hs⟩
          · exact mem_iUnion.mpr ⟨true,e q,⟨⟨hpos,hbox.1.2⟩,hp,hbox.2.2⟩,e.left_inv hs⟩⟩
  have hP := exists_stable_rectangular_window e P' hδ hCenter hZero hS (fun _ ↦ none)
    (fun _ ↦ rfl) (fun _ ↦ hRect none)
  have hQ := exists_stable_rectangular_window e Q' hδ hCenter hZero hS (fun s ↦ some s)
    (fun _ ↦ rfl) (fun s ↦ hRect (some s))
  refine ⟨⟨P',hP.1,hP.2⟩,⟨Q',hQ.1,hQ.2⟩,rfl,rfl,rfl,fun s ↦ congrArg (fun V : Set Plane ↦ e.symm '' V) (hReadSector s),?_,?_,?_⟩
  · intro s
    exact image_mono (prod_mono Subset.rfl (bankAxis_subset hδ (some s)))
  · intro s t q hq
    obtain ⟨_,hRead,_,hCl⟩ := rectangularChart_rays_border_quadrants e hδ hTarget
    have hq' : q ∈ e.source ∧ (e q).1 = 0 ∧ (e q).2 ∈ rectangularChartHalf δ s := by
      exact Eq.mp (congrArg (fun V : Set M ↦ q ∈ V) (hRead s)) hq
    constructor
    · intro hc
      by_contra hn
      have hContinuous : ContinuousAt (fun z ↦ (e z).2) q := (e.continuousAt hq'.1).snd
      have hSide (v : M) (hv : v ∈ Q'.bank t) :
          if t then 0 ≤ (e v).2 else (e v).2 ≤ 0 := by
        obtain ⟨z,hz,rfl⟩ := hv
        rw [e.right_inv (hRect (some t) hz)]
        cases t
        · exact hz.2.2.le
        · exact hz.2.1.le
      cases s <;> cases t
      · exact hn rfl
      · have hqNeg : (e q).2 ∈ Ioo (-δ) 0 := hq'.2.2
        have hNear : ∀ᶠ v in 𝓝 q, (e v).2 < 0 :=
          hContinuous.preimage_mem_nhds (Iio_mem_nhds hqNeg.2)
        obtain ⟨v,hv,hvneg⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hNear).exists
        exact (not_lt_of_ge (hSide _ hv)) hvneg
      · have hqPos : (e q).2 ∈ Ioo 0 δ := hq'.2.2
        have hNear : ∀ᶠ v in 𝓝 q, 0 < (e v).2 :=
          hContinuous.preimage_mem_nhds (Ioi_mem_nhds hqPos.1)
        obtain ⟨v,hv,hvpos⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hNear).exists
        exact (not_lt_of_ge (hSide _ hv)) hvpos
      · exact hn rfl
    · intro he
      subst t
      exact (closure_mono (image_mono (hReadSector s).symm.subset)) ((hCl true s).1 hq)
  · intro s
    have hh := ((rectangularChart_rays_border_quadrants e hδ hTarget).2.2.2 true s).2
    exact hh.trans (closure_mono (image_mono (hReadSector s).symm.subset))

/-- Away from the closed slit, every old centered bank persists with
the same label and exactly the same open points after a common shrink.
This compares the material sets of the germs on both stages. -/
public theorem MaterialCenteredBankFamily.exists_preserved_of_sdiff_closed
    {A T : Set M} {x : M} {ι : Type}
    (P : MaterialCenteredBankFamily A x ι) (hT : IsClosed T) (hx : x ∉ T) :
    ∃ Q : MaterialCenteredBankFamily (A \ T) x ι,
      Q.banks.window ⊆ Tᶜ ∩ P.banks.window ∧
      ∀ i, Q.banks.bank i = Q.banks.window ∩ P.banks.bank i := by
  obtain ⟨R,hSub,hR⟩ := P.exists_restrict hT.isOpen_compl hx
  have hEq : R.banks.window ∩ A = R.banks.window ∩ (A \ T) := by
    ext z
    exact ⟨fun h ↦ ⟨h.1,h.2,(hSub h.1).1⟩,fun h ↦ ⟨h.1,h.2.1⟩⟩
  let Q' : MaterialFaceLocalBanks (A \ T) x ι :=
    ⟨R.banks.window,R.banks.isOpen_window,R.banks.mem_window,R.banks.bank,R.banks.open_bank,
      R.banks.connected_bank,R.banks.disjoint_bank,R.banks.union_bank.trans hEq⟩
  exact ⟨⟨Q',R.approaches,R.shrink⟩,hSub,hR⟩

/-- On a punctured old ray, an actual successor lift automatically takes
its unique adjacent bank. Its lifted endpoint agrees with any actual
slit-side lift approaching on that same bank. An opposite bank gives
the other endpoint germ. -/
public theorem MaterialCutOpen.prefixSplice_endpoint_limits
    {A : Set M} {x : ↥(closure A)} (Q : MaterialCenteredBankFamily A x.val Bool)
    {J K : Type*} {l : Filter J} {m : Filter K}
    {u : J → MaterialCutOpen A} {v : K → MaterialCutOpen A}
    {S : Set M} (hSW : S ⊆ Q.banks.window) (s : Bool)
    (hExclusive : ∀ q ∈ S, ∀ t, q ∈ closure (Q.banks.bank t) → t = s)
    (huProj : Tendsto (fun t ↦ (u t).project.val) l (𝓝 x.val))
    (hvProj : Tendsto (fun t ↦ (v t).project.val) m (𝓝 x.val))
    (hu : ∀ᶠ t in l, (u t).project.val ∈ S)
    (hv : ∀ᶠ t in m, (v t).side.IsOn (Q.banks.bank s)) :
    let c (i : Bool) : MaterialCutOpen A := ⟨x,MaterialBankGerm.ofBank Q i⟩
    Tendsto u l (𝓝 (c s)) ∧ Tendsto v m (𝓝 (c s)) ∧ c (!s) ≠ c s := by
  intro c
  have hu' : ∀ᶠ t in l, (u t).side.IsOn (Q.banks.bank s) := hu.mono fun t ht ↦ by
    obtain ⟨b,hb,_⟩ := (u t).side.existsUnique_isOn_bank Q.banks (hSW ht)
    exact (hExclusive _ ht b (MaterialBankGerm.mem_closure_of_isOn hb)) ▸ hb
  refine ⟨MaterialCutOpen.tendsto_of_eventually_on_centered_bank x Q s
      (tendsto_subtype_rng.mpr huProj) hu',
    MaterialCutOpen.tendsto_of_eventually_on_centered_bank x Q s
      (tendsto_subtype_rng.mpr hvProj) hv,?_⟩
  intro he
  let d := MaterialCutOpen.projectFiberEquivBank x Q
  have hs : d.symm (!s) = d.symm s := by
    apply Subtype.ext
    exact (MaterialCutOpen.projectFiberEquivBank_symm_apply x Q (!s)).trans
      (he.trans (MaterialCutOpen.projectFiberEquivBank_symm_apply x Q s).symm)
  have hS := d.symm.injective hs
  cases s <;> contradiction

namespace RegularBallCoordinateArrangement

open scoped ContDiff

variable {E : Type*} [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph
local notation "I" => Icc (0 : ℝ) 1

/-- Native realization of the two successor shore pairs of a minimizing
slit at an original frontier. Each boundary half-ray continues into
exactly one of the two actual successor shore banks; the new slit has
both banks over its inward trace. -/
public theorem exists_original_frontier_prefixSplice_shore_banks
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph) :
    let x := (F.chart f).symm z
    let C := connectedComponentIn U (F.representative f).val
    let A := C \ ⋃ d : {d : Fin (F.cuts f).length // d.val < k}, F.path ⟨f,d.val⟩ '' I
    let T := F.path ⟨f,k⟩ '' I
    ∃ (e : OpenPartialHomeomorph M Plane) (δ : ℝ) (P : MaterialCenteredBankFamily A x Unit)
      (Q : MaterialCenteredBankFamily (A \ T) x Bool), 0 < δ ∧ x ∈ e.source ∧ e x = 0 ∧
      e.target = Ioo (-δ) δ ×ˢ Ioo (-δ) δ ∧
      P.banks.window = e.source ∧ Q.banks.window = e.source ∧
      (∀ s, Q.banks.bank s ⊆ P.banks.bank ()) ∧
      (∀ s, e.symm '' ({0} ×ˢ rectangularChartHalf δ s) ⊆ D.graph) ∧
      e.symm '' (Ioo 0 δ ×ˢ {0}) ⊆ T ∧
      (∀ s t q, q ∈ e.symm '' ({0} ×ˢ rectangularChartHalf δ s) →
        (q ∈ closure (Q.banks.bank t) ↔ t = s)) ∧
      (∀ s, e.symm '' (Ioo 0 δ ×ˢ {0}) ⊆ closure (Q.banks.bank s)) ∧
      ∃! p : ↥(MaterialCutOpen.boundary A), p.val.project.val = x := by
  intro x C A T
  obtain ⟨e,δ,hδ,hx,hTip,hTarget,hRead⟩ :=
    D.exists_prefix_splice_original_frontier_chart hr hC2 F f j hChart hMin k hDir hGraph
  obtain ⟨P,Q,hPW,hQW,_,_,hIn,hExcl,hBoth⟩ := exists_prefixSplice_centered_banks e hδ hx hTip hTarget
    (fun q hq ↦ (hRead q hq).1) (fun q hq ↦ (hRead q hq).2.1)
  obtain ⟨_,hOld,hSlit,_⟩ := rectangularChart_rays_border_quadrants e hδ hTarget
  refine ⟨e,δ,P,Q,hδ,hx,hTip,hTarget,hPW,hQW,hIn,?_,?_,hExcl,hBoth,?_⟩
  · intro s q hq
    have hq' : q ∈ e.source ∧ (e q).1 = 0 ∧ (e q).2 ∈ rectangularChartHalf δ s :=
      Eq.mp (congrArg (fun V : Set M ↦ q ∈ V) (hOld s)) hq
    exact ((hRead q hq'.1).2.2.1).mpr hq'.2.1
  · intro q hq
    have hq' : q ∈ e.source ∧ (e q).1 ∈ Ioo 0 δ ∧ (e q).2 = 0 :=
      Eq.mp (congrArg (fun V : Set M ↦ q ∈ V) (hSlit true)) hq
    exact ((hRead q hq'.1).2.2.2).mpr ⟨hq'.2.1.1.le,hq'.2.2⟩

  · have hSub : P.banks.bank () ⊆ A :=
      (subset_iUnion P.banks.bank ()).trans (P.banks.union_bank.symm ▸ inter_subset_right)
    have hxC : x ∈ closure A := closure_mono hSub (P.approaches ())
    have hxA : x ∉ A := by
      rw [(hRead x hx).1,hTip]
      exact lt_irrefl _
    let p : MaterialCutOpen A := ⟨⟨x,hxC⟩,MaterialBankGerm.ofBank P ()⟩
    have hp : p ∈ MaterialCutOpen.boundary A := ⟨hxC,fun h ↦ hxA (interior_subset h)⟩
    refine ⟨⟨p,hp⟩,rfl,?_⟩
    rintro ⟨⟨⟨v,hvC⟩,g⟩,hv⟩ he
    change v = x at he
    subst v
    have hg : g = MaterialBankGerm.ofBank P () := by
      obtain ⟨i,hi⟩ := (MaterialBankGerm.equivBank P).surjective g
      cases i
      exact hi.symm
    exact Subtype.ext (congrArg (MaterialCutOpen.mk ⟨x,hxC⟩) hg)

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
