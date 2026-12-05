module

public import LeanGeometry.Ilmanen1995.MaterialPrefixBoundaryOpenOccurrences
public import LeanGeometry.Ilmanen1995.MaterialBoundaryEndpointPairing
public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalog
public import LeanGeometry.Ilmanen1995.RegularBallMarkedVertexCatalog
import all LeanGeometry.Ilmanen1995.RegularBallMarkedVertexCatalog
import all LeanGeometry.Ilmanen1995.RegularBallOriginalBankBasis

/-! # Retained endpoint fibers at actual original material vertices -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
set_option quotPrecheck false in
local notation "atEnd[" L "," u "]" => L (Prod.fst u) (if Prod.snd u then (1 : I) else 0)

private theorem bool_equiv_kept_of_four {J : Type*} [Finite J] (T : J → Prop)
    (hFour : Nonempty (Bool × Bool ≃ J)) (hTwo : Nonempty (Bool ≃ {j // ¬ T j})) :
    Nonempty (Bool ≃ {j // T j}) := by
  classical
  obtain ⟨e⟩ := hFour
  obtain ⟨d⟩ := hTwo
  have h4 : Nat.card J = 4 := by
    rw [← Nat.card_congr e, Nat.card_prod]
    simp [Nat.card_eq_fintype_card]
  have h2 : Nat.card {j // ¬ T j} = 2 := by
    rw [← Nat.card_congr d]
    simp [Nat.card_eq_fintype_card]
  have hTotal := Nat.card_congr (Equiv.sumCompl T)
  rw [Nat.card_sum,h2,h4] at hTotal
  have hCnt : Nat.card {j // T j} = 2 := by omega
  let _ := Fintype.ofFinite {j // T j}
  exact ⟨Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card (α := {j // T j}),hCnt]; decide)⟩

private theorem fullPort_equiv_four {M J : Type*} [TopologicalSpace M] {B : Set M}
    (lift : J → I → ↥(MaterialCutOpen.boundary B))
    (hTable : ∀ z : ↥(MaterialCutOpen.boundary B),
      z.val.project.val ∈ range (fun u : J × Bool ↦ (atEnd[lift,u]).val.project.val) →
      Nonempty (Bool ≃ {u : J × Bool // atEnd[lift,u] = z}))
    {x : M} (hx : x ∈ range (fun u : J × Bool ↦ (atEnd[lift,u]).val.project.val))
    (hB : Nonempty (Bool ≃ {z : ↥(MaterialCutOpen.boundary B) // z.val.project.val = x})) :
    Nonempty (Bool × Bool ≃
      {u : J × Bool // (atEnd[lift,u]).val.project.val = x}) := by
  classical
  obtain ⟨e⟩ := hB
  let endAt (u : J × Bool) : ↥(MaterialCutOpen.boundary B) := atEnd[lift,u]
  let Z := {z : ↥(MaterialCutOpen.boundary B) // z.val.project.val = x}
  let V (z : Z) := {u : J × Bool // endAt u = z.val}
  let E (z : Z) : V z ≃ Bool := (hTable z.val (z.property.symm ▸ hx)).some.symm
  let S : {u : J × Bool // (atEnd[lift,u]).val.project.val = x} ≃ (Σ z : Z, V z) :=
    { toFun := fun u ↦ ⟨⟨endAt u.val,u.property⟩,⟨u.val,rfl⟩⟩
      invFun := fun p ↦ ⟨p.2.val,
        (congrArg (fun z : ↥(MaterialCutOpen.boundary B) ↦ z.val.project.val) p.2.property).trans
          p.1.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨z,hz⟩,⟨u,hu⟩⟩
        change endAt u = z at hu
        subst z
        rfl }
  exact ⟨((e.prodCongr (Equiv.refl Bool)).trans (Equiv.sigmaEquivProdOfEquiv E).symm).trans S.symm⟩

namespace RegularBallCoordinateArrangement

variable {M E ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph), F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph), PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val) (F.cuts f))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
  (depth : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ) (α : ι → ℝ → M)
  {V : Set M} {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i + 1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => Σ i : ι ⊕ F.Cut, Fin (n i)
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "A" => F.prefixFace f (depth f)
local notation "B" => F.finalFace f
local notation "G" => (⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth
local notation "includedEdge" => MaterialIntervalSubdivision.retainedEdge (F.prefixArcEmbedding (ι := ι) depth) n
set_option quotPrecheck false in
local notation "Keep" => fun (s : Shore) ↦ s.1 ∈ range includedEdge
local notation "Ret" => {s : Shore // Keep s}
set_option quotPrecheck false in
local notation "Bdry" X => ↥(MaterialCutOpen.boundary X)

omit [T2Space M] [FiniteDimensional ℝ E] [Finite ι] in
private theorem edge_retained_iff_index (e : Edge) :
    e ∈ range includedEdge ↔ e.1 ∈ range (F.prefixArcEmbedding (ι := ι) depth) := by
  constructor
  · rintro ⟨d,rfl⟩
    exact mem_range_self _
  · obtain ⟨i,d⟩ := e
    rintro ⟨t,rfl⟩
    exact ⟨⟨t,d⟩,rfl⟩

omit [T2Space M] [FiniteDimensional ℝ E] [Finite ι] in
private theorem slit_index_retained_iff (k : F.Cut) :
    Sum.inr k ∈ range (F.prefixArcEmbedding (ι := ι) depth) ↔ k.2.val < depth k.1 := by
  constructor
  · rintro ⟨t,ht⟩
    cases t with
    | inl i => exact (Sum.inl_ne_inr ht).elim
    | inr c =>
      have h := Sum.inr.inj ht
      exact h ▸ c.property
  · intro hk
    exact ⟨Sum.inr ⟨k,hk⟩,rfl⟩

include data in
omit [T2Space M] [FiniteDimensional ℝ E] [Finite ι] in
private theorem fullEndpoint_mem_underlying_path (u : Edge × Bool) :
    periodicEdgeEndpoint Γ p u ∈ Γ u.1.1 '' I := by
  have hx : periodicEdgeEndpoint Γ p u ∈ periodicGraphClosedEdge Γ p u.1 := by
    rw [← data.directedPath_range u]
    exact ⟨0,data.directedPath_start u⟩
  exact (data.cover u.1.1).symm ▸
    (mem_iUnion.mpr ⟨u.1.2,hx⟩ : periodicEdgeEndpoint Γ p u ∈
      ⋃ t : Fin (n u.1.1), periodicGraphClosedEdge Γ p ⟨u.1.1,t⟩)

include data in
omit [T2Space M] [FiniteDimensional ℝ E] [Finite ι] in
private theorem exists_fine_physicalPort_on_cut
    (k : Fin (F.cuts f).length) {x : M} (hx : x ∈ F.path ⟨f,k⟩ '' I)
    (hxGraph : x ∈ D.graph) :
    ∃ (m : Fin (n (Sum.inr ⟨f,k⟩))) (b : Bool),
      periodicEdgeEndpoint Γ p (⟨Sum.inr ⟨f,k⟩,m⟩,b) = x := by
  let d : ι ⊕ F.Cut := Sum.inr ⟨f,k⟩
  obtain ⟨m,η,hη,hηx⟩ := mem_iUnion.mp (data.cover d ▸ (show x ∈ Γ d '' I from hx))
  have hηI : η ∈ I := ⟨(data.node_mem_unitInterval d m.castSucc).1.trans hη.1,
    hη.2.trans (data.node_mem_unitInterval d m.succ).2⟩
  by_cases h0 : η = 0
  · have hBound : p d m.castSucc = η :=
      le_antisymm hη.1 ((h0.symm ▸ (data.node_mem_unitInterval d m.castSucc).1))
    exact ⟨m,false,by change Γ d (p d m.castSucc) = x; rw [hBound]; exact hηx⟩
  by_cases h1 : η = 1
  · have hBound : p d m.succ = η :=
      le_antisymm (h1.symm ▸ (data.node_mem_unitInterval d m.succ).2) hη.2
    exact ⟨m,true,by change Γ d (p d m.succ) = x; rw [hBound]; exact hηx⟩
  have hxU := connectedComponentIn_subset _ _
    (F.open_path_subset_face ⟨f,k⟩ ⟨η,⟨lt_of_le_of_ne hηI.1 (Ne.symm h0),lt_of_le_of_ne hηI.2 h1⟩,hηx⟩)
  exact (hxU.2 hxGraph).elim

include j hCharts hMin data in
omit [T2Space M] [FiniteDimensional ℝ E] [Finite ι] in
private theorem fineSlitPorts_equiv_bool_of_inactive_hit
    {x : M} (hxGraph : x ∈ D.graph) (k : Fin (F.cuts f).length) (hk : ¬ k.val < depth f)
    (hx : x ∈ F.path ⟨f,k⟩ '' I) :
    Nonempty (Bool ≃ {u : Shore × Bool //
      periodicEdgeEndpoint Γ p (u.1.1,u.2) = x ∧ ¬ Keep u.1}) := by
  classical
  obtain ⟨z,w,hDir,hz⟩ := D.slit_hit_parameters F f k hx hxGraph
  let SlitPort := {u : Edge × Bool // periodicEdgeEndpoint Γ p u = x ∧
    ∃ t : Fin (F.cuts f).length, u.1.1 = Sum.inr ⟨f,t⟩}
  let : Subsingleton SlitPort := by
    simpa only [hz] using D.ownSlitPort_subsingleton F f (j f) (hCharts f) (hMin f) k
      hDir (hz.symm ▸ hxGraph) data
  obtain ⟨m,b,hPort⟩ := D.exists_fine_physicalPort_on_cut F f α data k hx hxGraph
  let d : Edge := ⟨Sum.inr ⟨f,k⟩,m⟩
  let dPort : SlitPort := ⟨(d,b),hPort,⟨k,rfl⟩⟩
  let read (s : Bool) : F.RefinedOpenShoreLabel α p f d :=
    ⟨some s,⟨k,rfl⟩⟩
  let J := {u : Shore × Bool // periodicEdgeEndpoint Γ p (u.1.1,u.2) = x ∧ ¬ Keep u.1}
  let g (s : Bool) : J := ⟨(⟨d,read s⟩,b),hPort,fun h ↦ hk
    ((D.slit_index_retained_iff F depth ⟨f,k⟩).mp ((D.edge_retained_iff_index F depth d).mp h))⟩
  have hInj : Injective g := by
    intro s t h
    have he := congrArg (fun u : J ↦ u.val.1.2.val) h
    have hs : (some s : Option Bool) = some t := he
    exact Option.some.inj hs
  have hSurj : Surjective g := by
    rintro ⟨⟨⟨u,hLabel⟩,a⟩,hu,hKeep⟩
    have hSigned : ∃ t : Bool, hLabel.val = some t := by
      cases hL : hLabel.val with
      | some t => exact ⟨t,rfl⟩
      | none =>
        have hh := hLabel.property
        rw [hL] at hh
        obtain ⟨i,hi⟩ := hh.1
        exact (hKeep ((D.edge_retained_iff_index F depth u).mpr ⟨Sum.inl i,hi.symm⟩)).elim
    obtain ⟨s,hs⟩ := hSigned
    have hOwn := hLabel.property
    rw [hs] at hOwn
    have hEq : (⟨(u,a),hu,hOwn⟩ : SlitPort) = dPort := Subsingleton.elim _ _
    have he : (u,a) = (d,b) := congrArg Subtype.val hEq
    have ha : a = b := congrArg Prod.snd he
    have hd : u = d := congrArg Prod.fst he
    subst u a
    have hLabelEq : hLabel = read s := Subtype.ext hs
    subst hLabel
    exact ⟨s,rfl⟩
  exact ⟨Equiv.ofBijective g ⟨hInj,hSurj⟩⟩

include j hCharts hMin data in
omit [T2Space M] in
set_option maxHeartbeats 1200000 in
/-- On the original physical graph, the retained normalized shores at
every actual prefix vertex have exactly two ports over each lifted
boundary point. An inactive same-face slit merges the two fine germs
and deletes exactly its two signed inlet ports. All other original
vertex fibers are preserved by local agreement of the material faces. -/
public theorem exists_retained_originalVertex_endpoint_equiv (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (P : MaterialCutOpen.RetainedBoundaryPresentation A B G)
    (lift : Shore → I → Bdry B)
    (hLiftRead : ∀ s t, (lift s t).val.project.val = periodicGraphEdgePath Γ p s.1 t.val)
    (hFull : ∀ z : Bdry B, z.val.project.val ∈ periodicGraphVertices Γ p →
      Nonempty (Bool ≃ {u : Shore × Bool // atEnd[lift,u] = z}))
    (coarse : Ret → I → Bdry A)
    (hCompare : ∀ u t, ∃ h : (lift u.val t).val.project.val ∈ G,
      coarse u t = P.map ⟨lift u.val t,h⟩)
    (q : Bdry A) (hqG : q.val.project.val ∈ D.graph)
    (hqV : q.val.project.val ∈ periodicGraphVertices Γ p) :
    Nonempty (Bool ≃ {u : Ret × Bool // atEnd[coarse,u] = q}) := by
  classical
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let x := q.val.project.val
  let ep (u : Shore × Bool) := periodicEdgeEndpoint Γ p (u.1.1,u.2)
  let e (u : Shore × Bool) := atEnd[lift,u]
  let e₀ (u : Ret × Bool) := atEnd[coarse,u]
  let thaw (u : Ret × Bool) : Shore × Bool := (u.1.val,u.2)
  have hEp (u : Shore × Bool) : (e u).val.project.val = ep u := by
    cases hb : u.2 <;> simpa [e,ep,hb,periodicEdgeEndpoint,periodicGraphEdgePath]
      using hLiftRead u.1 (if u.2 then 1 else 0)
  have hQ (u : Ret × Bool) : ∃ hu : (e (thaw u)).val.project.val ∈ G,
      e₀ u = P.map ⟨e (thaw u),hu⟩ := hCompare u.1 _
  have hEp₀ (u : Ret × Bool) : (e₀ u).val.project.val = ep (thaw u) := by
    obtain ⟨hu,h⟩ := hQ u
    exact (congrArg (fun b : Bdry A ↦ b.val.project.val) h).trans
      ((P.project_map ⟨e (thaw u),hu⟩).trans (hEp (thaw u)))
  obtain ⟨v,hv⟩ := P.isQuotientMap.surjective q
  have hvX : v.val.val.project.val = x := (P.project_map v).symm.trans
    (congrArg (fun b : Bdry A ↦ b.val.project.val) hv)
  let Q := {u : Ret × Bool // e₀ u = q}
  by_cases hInactive : ∃ k : Fin (F.cuts f).length, ¬ k.val < depth f ∧ x ∈ F.path ⟨f,k⟩ '' I
  · obtain ⟨k,hk,hxK⟩ := hInactive
    obtain ⟨z,w,hDir,hz⟩ := D.slit_hit_parameters F f k hxK hqG
    obtain ⟨i,hi,hOnly,_⟩ := D.original_score_at_material_slit_endpoint F f (j f)
      (hCharts f) (hMin f) k hDir (hz.symm ▸ hqG)
    have hRead (l : Option (Fin D.n)) : D.complexScore (j f) l z = D.score l x := by
      change D.score l ((materialComplexChart (S.charts (j f))).symm z) = D.score l x
      rw [← hCharts f,hz]
    have hi' := (hRead i).symm.trans hi
    have hlo (l : Option (Fin D.n)) (hl : l ≠ i) : D.score l x ≠ 0 :=
      fun he ↦ hl (hOnly l ((hRead l).trans he))
    have hxA : x ∈ closure (connectedComponentIn U (F.representative f).val) :=
      closure_mono sdiff_subset (frontier_subset_closure q.property)
    have hxKall : x ∈ F.closedFaceSlits f := mem_iUnion.mpr ⟨k,hxK⟩
    have hNo : x ∉ F.prefixClosedSlits f (depth f) := by
      intro hm
      obtain ⟨t,ht⟩ := mem_iUnion.mp hm
      by_cases htK : t.val = k
      · exact hk (htK ▸ t.property)
      · exact D.material_original_endpoint_not_mem_other_closed_slit F f (j f) (hCharts f) (hMin f)
          k hDir (hz.symm ▸ hqG) t.val htK (hz ▸ ht)
    obtain ⟨C⟩ : Nonempty (MaterialCenteredBankFamily A x Unit) := by
      simpa only [ite_eq_right hNo] using D.exists_centered_prefixFace_banks_of_one_active_score
        F j hCharts hMin hr hC2 f (depth f) hxA i hi' hlo
    obtain ⟨C'⟩ : Nonempty (MaterialCenteredBankFamily B x Bool) := by
      simpa only [ite_eq_left hxKall] using D.exists_centered_finalFace_banks_of_one_active_score
        hr hC2 F f (j f) (hCharts f) (hMin f) hxA i hi' hlo
    have hxFB : x ∈ frontier B := hvX ▸ v.val.property
    let points := MaterialCutOpen.boundaryFiberEquivBank hxFB C'
    let single := MaterialCutOpen.boundaryFiberEquivBank q.property C
    have hUnique (u : Bdry A) (hu : u.val.project.val = x) : u = q := by
      exact congrArg Subtype.val (single.symm.injective (Subsingleton.elim
        (single.symm ⟨u,hu⟩) (single.symm ⟨q,rfl⟩)))
    obtain ⟨del⟩ := D.fineSlitPorts_equiv_bool_of_inactive_hit F j hCharts hMin f depth α data hqG k hk hxK
    have hXRange : x ∈ range (fun u : Shore × Bool ↦ (e u).val.project.val) :=
      ⟨(del false).val,(hEp _).trans (del false).property.1⟩
    have hTable (w : Bdry B) (hw : w.val.project.val ∈ range
        (fun u : Shore × Bool ↦ (e u).val.project.val)) :
        Nonempty (Bool ≃ {u : Shore × Bool // e u = w}) := by
      obtain ⟨u,hu⟩ := hw
      apply hFull w
      change (e u).val.project.val = w.val.project.val at hu
      rw [← hu,hEp]
      exact mem_range_self _
    obtain ⟨four⟩ := fullPort_equiv_four lift hTable hXRange ⟨points⟩
    let At := {u : Shore × Bool // (e u).val.project.val = x}
    let dropEq : {u : Shore × Bool // ep u = x ∧ ¬ Keep u.1} ≃ {u : At // ¬ Keep u.val.1} :=
      { toFun := fun u ↦ ⟨⟨u.val,(hEp _).trans u.property.1⟩,u.property.2⟩
        invFun := fun u ↦ ⟨u.val.val,(hEp _).symm.trans u.val.property,u.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    obtain ⟨two⟩ := bool_equiv_kept_of_four (fun u : At ↦ Keep u.val.1) ⟨four⟩ ⟨del.trans dropEq⟩
    let finish : {u : At // Keep u.val.1} ≃ Q :=
      { toFun := fun u ↦
          ⟨(⟨u.val.val.1,u.property⟩,u.val.val.2),hUnique _
            ((hEp₀ _).trans ((hEp _).symm.trans u.val.property))⟩
        invFun := fun v ↦ ⟨⟨thaw v.val,(hEp _).trans
          ((hEp₀ v.val).symm.trans (congrArg (fun z : Bdry A ↦ z.val.project.val) v.property))⟩,v.val.1.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨two.trans finish⟩
  · have hKeep (u : Shore × Bool) (hu : ep u = x) : Keep u.1 := by
      have hS := u.1.2.property
      cases hSign : u.1.2.val with
      | none =>
        rw [hSign] at hS
        obtain ⟨⟨i,hi⟩,_⟩ := hS
        exact (D.edge_retained_iff_index F depth _).mpr ⟨Sum.inl i,hi.symm⟩
      | some s =>
        rw [hSign] at hS
        obtain ⟨k,hk⟩ := hS
        apply (D.edge_retained_iff_index F depth _).mpr
        rw [hk,D.slit_index_retained_iff]
        by_contra h
        have hh := D.fullEndpoint_mem_underlying_path F α data (u.1.1,u.2)
        change ep u ∈ Γ u.1.1.1 '' I at hh
        rw [hu,hk] at hh
        exact hInactive ⟨k,h,hh⟩
    let Cut := ⋃ d : {d : Fin (F.cuts f).length // ¬ d.val < depth f}, F.path ⟨f,d.val⟩ '' I
    have hCut : IsClosed Cut := isClosed_iUnion_of_finite fun d ↦ F.isClosed_closed_path ⟨f,d.val⟩
    have hxCut : x ∉ Cut := by
      intro hx'
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx'
      exact hInactive ⟨k.val,k.property,hk⟩
    have hLocal : A =ᶠ[𝓝 x] B := by
      filter_upwards [hCut.isOpen_compl.eventually_mem hxCut] with t ht
      apply propext
      constructor
      · intro h
        exact ⟨h.1,fun ht' ↦ by
          obtain ⟨k,hk⟩ := mem_iUnion.mp ht'
          by_cases he : k.val < depth f
          · exact h.2 (mem_iUnion.mpr ⟨⟨k,he⟩,hk⟩)
          · exact ht (mem_iUnion.mpr ⟨⟨k,he⟩,hk⟩)⟩
      · exact fun h ↦ F.finalFace_subset_prefixFace f (depth f) h
    obtain ⟨two⟩ := hFull v.val (hvX.symm ▸ hqV)
    let FQ := {u : Shore × Bool // e u = v.val}
    let toQ (u : FQ) : Q := by
      have hu : ep u.val = x := (hEp _).symm.trans
        ((congrArg (fun z : Bdry B ↦ z.val.project.val) u.property).trans hvX)
      let r : Ret × Bool := (⟨u.val.1,hKeep _ hu⟩,u.val.2)
      let m := Classical.choose (hQ r)
      have hm := Classical.choose_spec (hQ r)
      have hV : (⟨e (thaw r),m⟩ : {w : Bdry B // w.val.project.val ∈ G}) = v :=
        Subtype.ext u.property
      exact ⟨r,hm.trans (hV.symm ▸ hv)⟩
    let fromQ (u : Q) : FQ := by
      let m := Classical.choose (hQ u.val)
      have hm := Classical.choose_spec (hQ u.val)
      have hPx : (e (thaw u.val)).val.project.val = x :=
        (hEp _).trans ((hEp₀ _).symm.trans
          (congrArg (fun z : Bdry A ↦ z.val.project.val) u.property))
      have hMap : P.map ⟨e (thaw u.val),m⟩ = P.map v := hm.symm.trans (u.property.trans hv.symm)
      have hE := (P.eq_iff_of_eventuallyEq ⟨e (thaw u.val),m⟩ v (hPx.symm ▸ hLocal)).mp hMap
      exact ⟨thaw u.val,congrArg Subtype.val hE⟩
    exact ⟨two.trans ⟨toQ,fromQ,fun _ ↦ rfl,fun _ ↦ rfl⟩⟩

include j hCharts hMin data in
omit [T2Space M] in
/-- The native retained closed lift has a two-port fiber at every
original graph vertex above an actual prefix boundary point. -/
public theorem exists_native_retained_originalVertex_endpoint_equiv (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (P : MaterialCutOpen.RetainedBoundaryPresentation A B G)
    (lift : Shore → I → Bdry B)
    (hLiftRead : ∀ s t, (lift s t).val.project.val = periodicGraphEdgePath Γ p s.1 t.val)
    (hFull : ∀ z : Bdry B, z.val.project.val ∈ periodicGraphVertices Γ p →
      Nonempty (Bool ≃ {u : Shore × Bool // atEnd[lift,u] = z}))
    (q : Bdry A) (hqG : q.val.project.val ∈ D.graph)
    (hqV : q.val.project.val ∈ periodicGraphVertices Γ p) :
    let coarse := F.retainedBoundaryShoreLift f depth α data P (fun s : Shore ↦ s.1) lift hLiftRead
    Nonempty (Bool ≃ {u : Ret × Bool // atEnd[coarse,u] = q}) :=
  D.exists_retained_originalVertex_endpoint_equiv F j hCharts hMin f depth α data
    hr hC2 P lift hLiftRead hFull _
    (fun s t ↦ ⟨(F.retainedBoundaryFineShore f depth α data (fun s : Shore ↦ s.1) lift hLiftRead s t).property,
      rfl⟩) q hqG hqV

include j hCharts hMin data in
omit [T2Space M] [FiniteDimensional ℝ E] [Finite ι] in
/-- At an inactive same-face attachment on the original graph, the
retained ports are precisely the unsigned original ports when restricted
to the actual refined vertex. -/
public theorem retained_port_iff_unsigned_at_inactive_original_attachment
    {x : M} (hxG : x ∈ D.graph) (k : Fin (F.cuts f).length)
    (hk : ¬ k.val < depth f) (hxK : x ∈ F.path ⟨f,k⟩ '' I)
    (u : Shore × Bool) (hu : periodicEdgeEndpoint Γ p (u.1.1,u.2) = x) :
    Keep u.1 ↔ u.1.2.val = none := by
  obtain ⟨z,w,hDir,hz⟩ := D.slit_hit_parameters F f k hxK hxG
  have hS := u.1.2.property
  cases hSign : u.1.2.val with
  | none =>
    rw [hSign] at hS
    obtain ⟨⟨i,hi⟩,_⟩ := hS
    exact ⟨fun _ ↦ rfl,fun _ ↦ (D.edge_retained_iff_index F depth _).mpr ⟨Sum.inl i,hi.symm⟩⟩
  | some s =>
    rw [hSign] at hS
    obtain ⟨l,hl⟩ := hS
    have hTrace := D.fullEndpoint_mem_underlying_path F α data (u.1.1,u.2)
    rw [hu,hl] at hTrace
    have hEq : l = k := by
      by_contra hn
      exact D.material_original_endpoint_not_mem_other_closed_slit F f (j f) (hCharts f)
        (hMin f) k hDir (hz.symm ▸ hxG) l hn (hz ▸ hTrace)
    subst l
    constructor
    · intro h
      have hArc := (D.edge_retained_iff_index F depth _).mp h
      rw [hl] at hArc
      exact (hk ((D.slit_index_retained_iff F depth ⟨f,k⟩).mp hArc)).elim
    · exact fun h ↦ (Option.some_ne_none s h).elim

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
