module

public import LeanGeometry.Ilmanen1995.RegularBallMarkedOriginalCatalogLimits
public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedVertexBankLimits
public import LeanGeometry.Ilmanen1995.MaterialBoundaryShoreExtensions
import LeanGeometry.Ilmanen1995.MaterialOriginalEdgeSubdivisionSides
import all LeanGeometry.Ilmanen1995.RegularBallOriginalEdgeGermLiftIncidence
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels

/-! # Exhaustive catalogue endpoint labels at a marked regular original vertex -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

omit [FiniteDimensional ℝ E] in
private theorem originalPorts_equiv_bool {κ : Type*} {ι : Type*} [Finite ι]
    {α : ι → ℝ → M} {β : κ → ℝ → M} {V : Set M} {n : ι ⊕ κ → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision (Sum.elim α β) V n p)
    (hOld : (⋃ k, α k '' I) = D.graph)
    {x : M} (hx : x ∈ periodicGraphVertices (Sum.elim α β) p)
    (i : Option (Fin D.n)) (hi : D.score i x = 0)
    (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0) :
    Nonempty (Bool ≃ {d : (Σ k, Fin (n k)) × Bool //
      periodicEdgeEndpoint (Sum.elim α β) p d = x ∧ ∃ k : ι, d.1.1 = Sum.inl k}) := by
  obtain ⟨e,b,hb,hxS,h0,hTarget,hRead,hInactive⟩ := D.exists_regular_score_material_chart i hi
  let δ := b / 2
  have hδ : 0 < δ := half_pos hb
  have hδb : δ < b := half_lt_self hb
  let W := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  let R := Ioo 0 δ ×ˢ Ioo (-δ) δ
  have hBox : Icc (-δ) δ ×ˢ Icc (-δ) δ ⊆ e.target := by
    rw [hTarget]
    have hI : Icc (-δ) δ ⊆ Ioo (-b) b :=
      fun _ ht ↦ ⟨(neg_lt_neg hδb).trans_le ht.1,ht.2.trans_lt hδb⟩
    exact Set.prod_mono hI hI
  have hW : W ⊆ e.target := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hBox
  have hR : R ⊆ W := fun _ h ↦ ⟨⟨(neg_neg_of_pos hδ).trans h.1.1,h.1.2⟩,h.2⟩
  have hCenter : e.symm 0 = x := by rw [← h0,e.left_inv hxS]
  have hAxis (v : Plane) (hv : v ∈ W) :
      e.symm v ∈ D.graph ↔ v.1 = 0 := by
    have hZ := e.map_target (hW hv)
    have hScore := hRead hZ
    change D.score i (e.symm v) = (e (e.symm v)).1 at hScore
    rw [e.right_inv (hW hv)] at hScore
    constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      by_cases hki : k = i
      · subst k
        exact hScore.symm.trans hk
      · exact ((ne_of_gt (hInactive k (hOnly k hki) _ hZ)) (mul_eq_zero_of_right _ hk)).elim
    · exact fun h ↦ mem_iUnion.mpr ⟨i,hScore.trans h⟩
  let B : UnmarkedVertexBankChart (e.symm '' R) D.graph x :=
    ⟨e.symm,δ,hδ,hCenter,hBox,inter_eq_right.mpr (image_mono hR),by
      ext y
      constructor
      · rintro ⟨⟨v,hv,rfl⟩,hvG⟩
        exact ⟨v,⟨(hAxis v hv).mp hvG,hv.2⟩,rfl⟩
      · rintro ⟨v,hv,rfl⟩
        have hvW : v ∈ W := ⟨hv.1.symm ▸ ⟨neg_neg_of_pos hδ,hδ⟩,hv.2⟩
        exact ⟨mem_image_of_mem _ hvW,(hAxis v hvW).mpr hv.1⟩⟩
  let data₀ := data.restrict_original
  have hG : (⋃ d : Σ k : ι, Fin (n (Sum.inl k)),
      periodicGraphClosedEdge α (fun k ↦ p (Sum.inl k)) d) = D.graph := by
    refine Eq.trans ?_ hOld
    ext z
    constructor
    · intro hz
      obtain ⟨⟨k,t⟩,ht⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨k,(data₀.cover k).symm ▸ mem_iUnion.mpr ⟨t,ht⟩⟩
    · intro hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      obtain ⟨t,ht⟩ := mem_iUnion.mp (data₀.cover k ▸ hk)
      exact mem_iUnion.mpr ⟨⟨k,t⟩,ht⟩
  have hxG : x ∈ D.graph := mem_iUnion.mpr ⟨i,hi⟩
  have hxVert := data.mem_original_vertices_of_mem_original_carrier hx (hG.symm ▸ hxG)
  obtain ⟨ports,_⟩ := B.exists_tangent_endpointEquiv data₀ hG hxVert (half_pos hδ) (half_lt_self hδ)
  let Orig := {d : (Σ k : ι, Fin (n (Sum.inl k))) × Bool //
    periodicEdgeEndpoint α (fun k ↦ p (Sum.inl k)) d = x}
  let Full := {d : (Σ k, Fin (n k)) × Bool //
    periodicEdgeEndpoint (Sum.elim α β) p d = x ∧ ∃ k : ι, d.1.1 = Sum.inl k}
  let emb (d : Orig) : Full :=
    ⟨(⟨Sum.inl d.val.1.1,d.val.1.2⟩,d.val.2),d.property,⟨_,rfl⟩⟩
  have hEmb : Bijective emb := by
    constructor
    · rintro ⟨⟨⟨i,a⟩,s⟩,ha⟩ ⟨⟨⟨k,b⟩,t⟩,hb⟩ he
      have hp := congrArg Subtype.val he
      change ((⟨Sum.inl i,a⟩ : Σ k, Fin (n k)),s) = (⟨Sum.inl k,b⟩,t) at hp
      have hk := Sum.inl.inj (congrArg Sigma.fst (congrArg Prod.fst hp))
      subst k
      have hab : a = b := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst hp)).2
      subst b
      have hst : s = t := congrArg Prod.snd hp
      subst t
      rfl
    · rintro ⟨⟨⟨i,k⟩,b⟩,hk,⟨j,hj⟩⟩
      change i = Sum.inl j at hj
      subst i
      exact ⟨⟨(⟨j,k⟩,b),hk⟩,rfl⟩
  exact ⟨ports.trans (Equiv.ofBijective emb hEmb)⟩

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem originalEndpoint_port_eq {ι X : Type*} [TopologicalSpace X]
    {γ : ι → ℝ → X} {V : Set X} {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
    (data : MaterialIntervalSubdivision γ V n p) (i : ι)
    (hinj : InjOn (γ i) I) (s : Bool)
    (d e : Fin (n i) × Bool)
    (hd : periodicEdgeEndpoint γ p (⟨i,d.1⟩,d.2) = γ i (if s then 1 else 0))
    (he : periodicEdgeEndpoint γ p (⟨i,e.1⟩,e.2) = γ i (if s then 1 else 0)) : d = e := by
  let N (a : Fin (n i) × Bool) : Fin (n i + 1) := if a.2 then a.1.succ else a.1.castSucc
  let J : Fin (n i+1) := if s then Fin.last (n i) else 0
  have hJ : p i J = if s then 1 else 0 := by
    cases s
    · exact (data.ordered i).2.2.1
    · exact (data.ordered i).2.2.2
  have hNode (a : Fin (n i) × Bool)
      (ha : periodicEdgeEndpoint γ p (⟨i,a.1⟩,a.2) = γ i (if s then 1 else 0)) : N a = J := by
    have hh : γ i (p i (N a)) = γ i (p i J) := by
      rw [hJ]
      rcases a with ⟨v,t⟩
      cases t <;> exact ha
    exact (data.ordered i).2.1.injective
      (hinj (data.node_mem_unitInterval i _) (data.node_mem_unitInterval i _) hh)
  have h1 := congrArg Fin.val (hNode d hd)
  have h2 := congrArg Fin.val (hNode e he)
  rcases d with ⟨j,a⟩
  rcases e with ⟨k,b⟩
  cases s <;> cases a <;> cases b <;>
    simp [N,J] at h1 h2 ⊢ <;> omega

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem ownSlitPort_subsingleton
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph)
    {ι : Type*} {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p) :
    Subsingleton {d : (Σ i, Fin (n i)) × Bool //
      periodicEdgeEndpoint (Sum.elim α F.path) p d = (F.chart f).symm z ∧
        ∃ i : Fin (F.cuts f).length, d.1.1 = Sum.inr ⟨f,i⟩} := by
  let Γ := Sum.elim α F.path
  let x := (F.chart f).symm z
  have hOwn (u : (Σ i, Fin (n i)) × Bool)
      (hu : periodicEdgeEndpoint Γ p u = x) {i : Fin (F.cuts f).length}
      (hi : u.1.1 = Sum.inr ⟨f,i⟩) : i = k := by
    by_contra h
    apply D.material_original_endpoint_not_mem_other_closed_slit F f j hChart hMin k hDir hGraph i h
    have hxG : x ∈ periodicGraphClosedEdge Γ p u.1 := by
      rw [← data.directedPath_range u]
      exact ⟨0,(data.directedPath_start u).trans hu⟩
    have hWhole := (data.cover u.1.1).symm ▸
      (mem_iUnion.mpr ⟨u.1.2,hxG⟩ : x ∈ ⋃ t : Fin (n u.1.1), periodicGraphClosedEdge Γ p ⟨u.1.1,t⟩)
    rw [hi] at hWhole
    exact hWhole
  let i : ι ⊕ F.Cut := Sum.inr ⟨f,k⟩
  have hInj : InjOn (Γ i) I := by
    intro u hu v hv he
    exact congrArg Subtype.val ((F.embedding f k).injective
      (show Γ i (⟨u,hu⟩ : I).val = Γ i (⟨v,hv⟩ : I).val from he))
  have hX : ∃ s : Bool, x = Γ i (if s then 1 else 0) := by
    rcases hDir with h | h
    · refine ⟨false,?_⟩
      change (F.chart f).symm z = (F.chart f).symm
        (lineMap ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 0)
      rw [lineMap_apply_zero,← h]
    · refine ⟨true,?_⟩
      change (F.chart f).symm z = (F.chart f).symm
        (lineMap ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2 1)
      rw [lineMap_apply_one,← h]
  obtain ⟨s,hs⟩ := hX
  constructor
  rintro ⟨⟨⟨u,d⟩,a⟩,hu,⟨ku,hku⟩⟩ ⟨⟨⟨v,e⟩,b⟩,hv,⟨kv,hkv⟩⟩
  have h1 := hOwn (⟨u,d⟩,a) hu hku
  have h2 := hOwn (⟨v,e⟩,b) hv hkv
  subst ku kv
  change u = Sum.inr ⟨f,k⟩ at hku
  change v = Sum.inr ⟨f,k⟩ at hkv
  subst u v
  have heq := originalEndpoint_port_eq data i hInj s (d,a) (e,b) (hu.trans hs) (hv.trans hs)
  exact Subtype.ext (congrArg (fun u : Fin (n i) × Bool ↦ ((⟨i,u.1⟩ : Σ j, Fin (n j)),u.2)) heq)


set_option maxHeartbeats 1000000 in
/-- The whole admissible marked-vertex fibre consists of four labelled
ports. Each center shore has one original outgoing occurrence and one
signed inlet occurrence. The two inlet occurrences use the same physical
port and different fixed catalogue signs. All four lifts have the
corresponding actual one-sided limit. -/
public theorem exists_marked_vertex_catalog_limitEquiv
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) [Finite (ConnectedComponents ↥U)]
    (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph)
    {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
    (hOld : (⋃ t, α t '' I) = D.graph)
    (hCover : (⋃ d : Σ i, Fin (n i), periodicGraphClosedEdge (Sum.elim α F.path) p d) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I)
    (hMark : (F.chart f).symm z ∈ V)
    (Cat : ∀ d : Σ i, Fin (n i),
      MaterialOpenEdgeLiftCatalog (F.finalFace f)
        (fun t : ↥I° ↦ periodicGraphEdgePath (Sum.elim α F.path) p d t.val)
        (F.RefinedOpenShoreLabel α p f d)) :
    let x := (F.chart f).symm z
    let A := F.finalFace f
    let Γ := Sum.elim α F.path
    let Shore := F.RefinedBoundaryOpenShore α p f
    let End := {u : Shore × Bool // periodicEdgeEndpoint Γ p (u.1.1,u.2) = x}
    ∃ (B : MaterialCenteredBankFamily A x Bool) (hxA : x ∈ closure A)
      (E : Bool × Bool ≃ End) (inletSign : Equiv.Perm Bool),
      (∀ s, (E (s,false)).val.1.2.val = none) ∧
      (∀ s, (E (s,true)).val.1.2.val = some (inletSign s)) ∧
      ((E (false,true)).val.1.1,(E (false,true)).val.2) =
        ((E (true,true)).val.1.1,(E (true,true)).val.2) ∧
      ∀ s t : Bool,
        let u := (E (s,t)).val
        let c : MaterialCutOpen A := ⟨⟨x,hxA⟩,MaterialBankGerm.ofBank B s⟩
        Tendsto (fun q : ↥I° ↦ (Cat u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 q))
          (comap (Subtype.val : ↥I° → ℝ) (𝓝 (0 : ℝ))) (𝓝 c) := by
  classical
  intro x A Γ Shore End
  let Edge := Σ i, Fin (n i)
  let Port := Edge × Bool
  let Full := {d : Port // periodicEdgeEndpoint Γ p d = x ∧ ∃ t : ι, d.1.1 = Sum.inl t}
  let Slit := {d : Port // periodicEdgeEndpoint Γ p d = x ∧
    ∃ t : Fin (F.cuts f).length, d.1.1 = Sum.inr ⟨f,t⟩}
  obtain ⟨B,hx,ports,inlet,original,inletSign,hSign,hLimit⟩ :=
    D.exists_marked_original_catalog_tail_limits hr hC2 F j hCharts hMin f k hDir hGraph data hCover hMark Cat
  obtain ⟨i,hI,hOnly,_⟩ := D.original_score_at_material_slit_endpoint F f (j f)
    (hCharts f) (hMin f) k hDir hGraph
  have hXscore (l : Option (Fin D.n)) : D.complexScore (j f) l z = D.score l x := by
    change D.score l ((materialComplexChart (S.charts (j f))).symm z) =
      D.score l ((F.chart f).symm z)
    rw [hCharts f]
  have hI' := (hXscore i).symm.trans hI
  have hUnique (l : Option (Fin D.n)) (hl : l ≠ i) : D.score l x ≠ 0 :=
    fun hz ↦ hl (hOnly l ((hXscore l).trans hz))
  have hxV : x ∈ periodicGraphVertices Γ p := by
    have hh : periodicEdgeEndpoint Γ p (ports none).val = x := (ports none).property
    rw [← hh]
    exact mem_range_self _
  obtain ⟨oldPorts⟩ := D.originalPorts_equiv_bool data hOld hxV i hI' hUnique
  let slitSub : Subsingleton Slit := D.ownSlitPort_subsingleton F f (j f) (hCharts f)
    (hMin f) k hDir hGraph data
  have hOwn : ∃ t : Fin (F.cuts f).length, (ports none).val.1.1 = Sum.inr ⟨f,t⟩ := by
    have ha := (inlet false).property
    rw [hSign] at ha
    exact ha
  have hOriginal (s : Bool) : ∃ t : ι, (ports (some s)).val.1.1 = Sum.inl t := by
    have ha := (original s).property
    cases hs : (original s).val with
    | none =>
      rw [hs] at ha
      exact ha.1
    | some b =>
      rw [hs] at ha
      have hEq : (⟨(ports (some s)).val,(ports (some s)).property,ha⟩ : Slit) =
          ⟨(ports none).val,(ports none).property,hOwn⟩ := slitSub.elim _ _
      exact (Option.some_ne_none s (ports.injective (Subtype.ext (congrArg (fun d : Slit ↦ d.val) hEq)))).elim
  have hUnsigned {d : Edge} (hOwner : ∃ t : ι, d.1 = Sum.inl t)
      (label : F.RefinedOpenShoreLabel α p f d) : label.val = none := by
    rcases hOwner with ⟨t,ht⟩
    have hl := label.property
    cases hb : label.val with
    | none => rfl
    | some b =>
      rw [hb] at hl
      obtain ⟨u,hu⟩ := hl
      exact (Sum.inl_ne_inr (ht.symm.trans hu)).elim
  let old (s : Bool) : Full := ⟨(ports (some s)).val,(ports (some s)).property,hOriginal s⟩
  have hOldInj : Injective old := by
    intro s t he
    have hh : ports (some s) = ports (some t) := Subtype.ext (congrArg (fun d : Full ↦ d.val) he)
    exact Option.some.inj (ports.injective hh)
  have hOldSurj : Surjective old :=
    Finite.injective_iff_surjective_of_equiv oldPorts |>.mp hOldInj
  let fn (s : Bool × Bool) : End :=
    if s.2 then ⟨(⟨(ports none).val.1,inlet s.1⟩,(ports none).val.2),(ports none).property⟩
    else ⟨(⟨(ports (some s.1)).val.1,original s.1⟩,(ports (some s.1)).val.2),
      (ports (some s.1)).property⟩
  let read (u : End) : Port := (u.val.1.1,u.val.2)
  let sign (u : End) : Option Bool := u.val.1.2.val
  have hFnPort (s b : Bool) : read (fn (s,b)) = (ports (if b then none else some s)).val := by
    cases b <;> rfl
  have hFnSign (s b : Bool) : sign (fn (s,b)) = if b then some (inletSign s) else none := by
    cases b
    · exact hUnsigned (hOriginal s) (original s)
    · exact hSign s
  have hEndEq {u v : End} (huv : read u = read v) (hsv : sign u = sign v) : u = v := by
    rcases u with ⟨⟨⟨i,a⟩,b⟩,h⟩
    rcases v with ⟨⟨⟨j,c⟩,d⟩,h'⟩
    have hij : i = j := congrArg Prod.fst huv
    have hbd : b = d := congrArg Prod.snd huv
    subst j d
    have hac : a = c := Subtype.ext hsv
    subst c
    rfl
  have hFn : Bijective fn := by
    constructor
    · rintro ⟨s,b⟩ ⟨t,d⟩ h
      have hRead : (if b then none else some s : Option Bool) = (if d then none else some t) :=
        ports.injective (Subtype.ext ((hFnPort s b).symm.trans ((congrArg read h).trans (hFnPort t d))))
      have hSign' := (hFnSign s b).symm.trans ((congrArg sign h).trans (hFnSign t d))
      cases b <;> cases d
      · exact Prod.ext (Option.some.inj hRead) rfl
      · exact (Option.some_ne_none s hRead).elim
      · exact (Option.some_ne_none t hRead.symm).elim
      · exact Prod.ext (inletSign.injective (Option.some.inj hSign')) rfl
    · intro u
      have hAd := u.val.1.2.property
      cases hLab : u.val.1.2.val with
      | none =>
        rw [hLab] at hAd
        let v : Full := ⟨read u,u.property,hAd.1⟩
        obtain ⟨s,heq⟩ := hOldSurj v
        refine ⟨(s,false),hEndEq ?_ ?_⟩
        · exact (hFnPort s false).trans (congrArg Subtype.val heq)
        · exact (hFnSign s false).trans hLab.symm
      | some a =>
        rw [hLab] at hAd
        obtain ⟨s,hs⟩ := inletSign.surjective a
        have hEq : (⟨(ports none).val,(ports none).property,hOwn⟩ : Slit) =
            ⟨read u,u.property,hAd⟩ := slitSub.elim _ _
        refine ⟨(s,true),hEndEq ?_ ?_⟩
        · exact (hFnPort s true).trans (congrArg Subtype.val hEq)
        · exact (hFnSign s true).trans ((congrArg some hs).trans hLab.symm)
  refine ⟨B,hx,Equiv.ofBijective fn hFn,inletSign,(fun s ↦ hFnSign s false),(fun s ↦ hFnSign s true),
    (hFnPort false true).trans (hFnPort true true).symm,?_⟩
  intro s t
  have hFilter : comap (Subtype.val : ↥I° → ℝ) (𝓝[Ioi 0] 0) =
      comap (Subtype.val : ↥I° → ℝ) (𝓝 (0 : ℝ)) := by
    rw [nhdsWithin,comap_inf,comap_principal]
    have hEq : (Subtype.val : ↥I° → ℝ) ⁻¹' Ioi 0 = univ :=
      eq_univ_of_forall fun t ↦ t.property.1
    rw [hEq,principal_univ,inf_top_eq]
  have hParam (b : Bool) (t : ↥I°) : materialShoreOutgoingParam b t = catalogOutgoingParameter b t := by
    cases b <;> rfl
  simp only [hParam,← hFilter]
  cases t
  · exact (hLimit s).2
  · exact (hLimit s).1


/-- Every admissible catalogue port at the marked point has a limit, and
exactly two of those ports have any prescribed cut-open point over the
marked material vertex as their limit. -/
public theorem exists_marked_vertex_catalog_limits
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) [Finite (ConnectedComponents ↥U)]
    (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph)
    {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ} (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
    (hOld : (⋃ t, α t '' I) = D.graph)
    (hCover : (⋃ d : Σ i, Fin (n i), periodicGraphClosedEdge (Sum.elim α F.path) p d) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I)
    (hMark : (F.chart f).symm z ∈ V)
    (Cat : ∀ d : Σ i, Fin (n i),
      MaterialOpenEdgeLiftCatalog (F.finalFace f)
        (fun t : ↥I° ↦ periodicGraphEdgePath (Sum.elim α F.path) p d t.val)
        (F.RefinedOpenShoreLabel α p f d))
    (ζ : MaterialCutOpen (F.finalFace f)) (hζ : ζ.project.val = (F.chart f).symm z) :
    let x := (F.chart f).symm z
    let A := F.finalFace f
    let Γ := Sum.elim α F.path
    let Shore := F.RefinedBoundaryOpenShore α p f
    let lift (u : Shore × Bool) (t : ↥I°) := (Cat u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)
    let N := comap (Subtype.val : ↥I° → ℝ) (𝓝 (0 : ℝ))
    (∀ u : Shore × Bool, periodicEdgeEndpoint Γ p (u.1.1,u.2) = x →
      ∃ q : MaterialCutOpen A, q.project.val = x ∧ Tendsto (lift u) N (𝓝 q)) ∧
    Nonempty (Bool ≃ {u : Shore × Bool // periodicEdgeEndpoint Γ p (u.1.1,u.2) = x ∧
      Tendsto (lift u) N (𝓝 ζ)}) := by
  intro x A Γ Shore lift N
  obtain ⟨B,hx,E,_,_,_,_,hL⟩ :=
    D.exists_marked_vertex_catalog_limitEquiv hr hC2 F j hCharts hMin f k hDir hGraph
      data hOld hCover hMark Cat
  let End := {u : Shore × Bool // periodicEdgeEndpoint Γ p (u.1.1,u.2) = x}
  let fiber := {u : Shore × Bool // periodicEdgeEndpoint Γ p (u.1.1,u.2) = x ∧ Tendsto (lift u) N (𝓝 ζ)}
  let c (s : Bool) : MaterialCutOpen A := ⟨⟨x,hx⟩,MaterialBankGerm.ofBank B s⟩
  have hLimit (s t : Bool) : Tendsto (lift (E (s,t)).val) N (𝓝 (c s)) := hL s t
  refine ⟨?_,?_⟩
  · intro u hu
    obtain ⟨⟨s,t⟩,hs⟩ := E.surjective ⟨u,hu⟩
    have he : (E (s,t)).val = u := congrArg (fun v : End ↦ v.val) hs
    refine ⟨c s,rfl,?_⟩
    rw [← he]
    exact hLimit s t
  · let p₀ : ↥(closure A) := ⟨x,hx⟩
    let ef := MaterialCutOpen.projectFiberEquivBank p₀ B
    let s := ef ⟨ζ,Subtype.ext hζ⟩
    have hs : ζ = c s := by
      have he := congrArg (fun q : {v : MaterialCutOpen A // v.project = p₀} ↦ q.val)
        (ef.symm_apply_apply ⟨ζ,Subtype.ext hζ⟩)
      exact he.symm.trans (MaterialCutOpen.projectFiberEquivBank_symm_apply _ _ _)
    have hInj : Injective c := by
      intro a b h
      apply ef.symm.injective
      exact Subtype.ext ((MaterialCutOpen.projectFiberEquivBank_symm_apply _ _ _).trans
        (h.trans (MaterialCutOpen.projectFiberEquivBank_symm_apply _ _ _).symm))
    let fn (b : Bool) : fiber :=
      ⟨(E (s,b)).val,(E (s,b)).property,hs.symm ▸ hLimit s b⟩
    have hFn : Bijective fn := by
      constructor
      · intro a b h
        exact congrArg Prod.snd (E.injective (Subtype.ext (congrArg (fun u : fiber ↦ u.val) h)))
      · intro u
        obtain ⟨⟨a,b⟩,he⟩ := E.surjective (⟨u.val,u.property.1⟩ : End)
        have hv : (E (a,b)).val = u.val := congrArg (fun v : End ↦ v.val) he
        let : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
        let : NeBot N := materialShoreOutgoingFilter_neBot
        have hTo : Tendsto (lift u.val) N (𝓝 (c a)) := hv ▸ hLimit a b
        have ha : a = s := hInj ((tendsto_nhds_unique hTo u.property.2).trans hs)
        subst a
        exact ⟨b,Subtype.ext hv⟩
    exact ⟨Equiv.ofBijective fn hFn⟩


end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
