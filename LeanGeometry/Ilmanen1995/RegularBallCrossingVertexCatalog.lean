module

public import LeanGeometry.Ilmanen1995.MaterialCrossingGermIncidence
public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalogSections
public import LeanGeometry.Ilmanen1995.MaterialBoundaryShoreExtensions
import all LeanGeometry.Ilmanen1995.MaterialCrossingGermIncidence
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels
import LeanGeometry.Ilmanen1995.MaterialOriginalEdgeSubdivisionSides

/-! # Crossing vertices in the actual cut-open boundary shore catalogue -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement.FinalCrossingPatch

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {p : M} {i k : Option (Fin D.n)} {n : ℕ∞ω} (P : D.FinalCrossingPatch F p i k n)
  (α : ι → ℝ → M) {marks : Set M} {m : ι ⊕ F.Cut → ℕ} {q : ∀ j, Fin (m j+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks m q)
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))

local notation "Edge" => Σ j : ι ⊕ MaterialFaceSlitFamily.Cut F, Fin (m j)
local notation "Γ" => Sum.elim α F.path
local notation "A" => MaterialFaceSlitFamily.finalFace F f
local notation "Label" => MaterialFaceSlitFamily.RefinedOpenShoreLabel F α q f
local notation "Shore" => MaterialFaceSlitFamily.RefinedBoundaryOpenShore F α q f
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))
local notation "path" => slitDirectedEdgePath (materialSlitEdgePath Γ q)
local notation "port" => fun u : Shore × Bool ↦ (Sigma.fst (Prod.fst u), Prod.snd u)
set_option quotPrecheck false in
local notation "Catalog" => ∀ e : Edge, MaterialOpenEdgeLiftCatalog A
  (fun t : I° ↦ periodicGraphEdgePath Γ q e t.val) (Label e)

variable (catalog : ∀ e : (Σ j : ι ⊕ F.Cut, Fin (m j)),
  MaterialOpenEdgeLiftCatalog (F.finalFace f)
    (fun t : ↥(Ioo (0 : ℝ) 1) ↦ periodicGraphEdgePath (Sum.elim α F.path) q e t.val)
    (F.RefinedOpenShoreLabel α q f e))

private theorem outgoing_project_eq_directedPath (u : Shore × Bool) (t : I°) :
    ((catalog u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)).project.val =
      path (port u) (MaterialCutOpen.openUnitParam t) := by
  rw [(catalog u.1.1).project_lift]
  change materialSlitEdgePath Γ q u.1.1
    (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam u.2 t)) = _
  cases hb : u.2 <;> simp [slitDirectedEdgePath, hb]

include data in
private theorem tendsto_catalogShore_project (u : Shore × Bool) :
    Tendsto (fun t : I° ↦ ((catalog u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)).project.val)
      N₀ (𝓝 (periodicEdgeEndpoint Γ q (port u))) := by
  simp only [outgoing_project_eq_directedPath α f catalog]
  have hParam : Tendsto MaterialCutOpen.openUnitParam N₀ (𝓝 (0 : I)) := by
    rw [nhds_induced, tendsto_comap_iff]
    exact tendsto_comap
  rw [← data.directedPath_start (port u)]
  exact ((data.directedPath_embedding (port u)).continuous.tendsto (0 : I)).comp hParam

include data in
/-- The whole outgoing catalogue lift at a crossing port tends to the
selected quadrant's actual center germ. Eventual containment in its
open window identifies the moving side with that same quadrant. -/
public theorem tendsto_catalogShore_at_crossingBank [T2Space M]
    {b : ℝ} (hb : 0 < b) (hbR : b < P.crossing.radius) (a : P.CrossingBankLabel f)
    (u : Shore × Bool) (hu : periodicEdgeEndpoint Γ q (port u) = p) :
    Tendsto (fun t : I° ↦ (catalog u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t))
      N₀ (𝓝 (P.crossingBankCenter f hb hbR a)) := by
  let B := P.crossingBanks f b hb hbR.le
  let Q := B.bank a
  let c := P.crossingBankCenter f hb hbR a
  let v (t : I°) := (catalog u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)
  have hg : Tendsto (fun t ↦ (v t).project.val) N₀ (𝓝 p) :=
    hu ▸ tendsto_catalogShore_project α data f catalog u
  have hWindow : ∀ᶠ t in N₀, (v t).project.val ∈ B.window :=
    hg.eventually (B.isOpen_window.mem_nhds B.mem_window)
  have hQ : ∀ᶠ t in N₀, (v t).side.IsOn Q := by
    let _ := P.subsingleton_crossingBankLabel f
    filter_upwards [hWindow] with t ht
    obtain ⟨a',ha',_⟩ := (v t).side.existsUnique_isOn_bank B ht
    change (v t).side.IsOn (B.bank a)
    exact Subsingleton.elim a' a ▸ ha'
  apply _root_.tendsto_nhds.mpr
  intro O hO hCO
  have hc : c ∈ O := hCO
  obtain ⟨V,T,hVO,_,hRead,hSub⟩ := MaterialCutOpen.isOpen_iff_lifts.mp hO c hc
  have hpV : p ∈ V := hRead.1
  have hCOn : ∀ᶠ z in 𝓝 p, z ∈ Q → z ∈ T := by
    have h := hRead.2
    unfold c crossingBankCenter at h
    rw [MaterialBankGerm.isOn_ofBank_iff] at h
    unfold centeredCrossingBanks at h
    exact h
  obtain ⟨W,hWI,hWO,hpW⟩ := eventually_nhds_iff.mp hCOn
  filter_upwards [hg.eventually (hVO.mem_nhds hpV),hg.eventually (hWO.mem_nhds hpW),hQ]
    with t htV htW htQ
  apply hSub
  refine ⟨htV,?_⟩
  have hInW : W ∈ 𝓝 (v t).project.val := hWO.mem_nhds htW
  exact MaterialBankGerm.isOn_mono ((MaterialBankGerm.isOn_inter_nhds_iff hInW).mpr htQ)
    (fun z hz ↦ hWI z hz.2 hz.1)

include data in
private theorem directedPath_mem_openEdge (d : Edge × Bool) (t : I°) :
    path d (MaterialCutOpen.openUnitParam t) ∈ periodicGraphOpenEdge Γ q d.1 := by
  rw [← data.interior d.1]
  obtain ⟨e,s⟩ := d
  cases s
  · exact ⟨t.val,t.property,rfl⟩
  · exact ⟨1 - t.val,⟨sub_pos.mpr t.property.2,sub_lt_self _ t.property.1⟩,rfl⟩

include data P in
private theorem crossingPort_is_original (d : Edge × Bool)
    (hd : periodicEdgeEndpoint Γ q d = p) : ∃ o : ι, d.1.1 = Sum.inl o := by
  rcases d with ⟨⟨j,k⟩,s⟩
  cases j with
  | inl j => exact ⟨j,rfl⟩
  | inr j =>
    exfalso
    apply disjoint_left.mp P.disjoint_slits P.crossing.mem_source
    refine mem_iUnion.mpr ⟨j,?_⟩
    cases s
    · exact ⟨q (Sum.inr j) k.castSucc,data.node_mem_unitInterval _ _,hd⟩
    · exact ⟨q (Sum.inr j) k.succ,data.node_mem_unitInterval _ _,hd⟩

private theorem subsingleton_label_of_original (d : Edge) (hd : ∃ o : ι, d.1 = Sum.inl o) :
    Subsingleton (Label d) := by
  rcases d with ⟨j,k⟩
  cases j with
  | inl j => exact (F.refinedOpenShoreLabelOriginalEquiv α q f j k).injective.subsingleton
  | inr j =>
    obtain ⟨o,ho⟩ := hd
    exact (Sum.inr_ne_inl (show (Sum.inr j : ι ⊕ F.Cut) = Sum.inl o from ho)).elim

/-- Over the crossing point every lifted germ is the center of its
actual quadrant, identified by its open bank in the given chart. -/
public theorem exists_crossingBankCenter_eq_of_project [T2Space M]
    {b : ℝ} (hb : 0 < b) (hbR : b < P.crossing.radius)
    (z : MaterialCutOpen A) (hz : z.project.val = p) :
    ∃ a : P.CrossingBankLabel f, P.crossingBankCenter f hb hbR a = z := by
  rcases z with ⟨⟨x,hx⟩,g⟩
  change x = p at hz
  subst x
  let B := P.centeredCrossingBanks f b hb hbR
  obtain ⟨a,ha,_⟩ := g.existsUnique_isOn_bank B.banks B.banks.mem_window
  have hEq := g.eq_of_isOn_centered_bank B a ha
  refine ⟨a,?_⟩
  unfold crossingBankCenter
  rw [hEq]

include data P in
/-- A catalogue port at the physical crossing has an actual boundary
limit. Its material limit cannot leave the closed frontier. -/
public theorem exists_catalogShore_boundaryLimit_at_crossing [T2Space M]
    (u : Shore × Bool) (hu : periodicEdgeEndpoint Γ q (port u) = p) :
    ∃ z : ↥(MaterialCutOpen.boundary A), z.val.project.val = p ∧
      Tendsto (fun t : I° ↦ (catalog u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t))
        N₀ (𝓝 z.val) := by
  let _ : NeBot N₀ := materialShoreOutgoingFilter_neBot
  have hpFront : p ∈ frontier A := isClosed_frontier.mem_of_tendsto
    (hu ▸ tendsto_catalogShore_project α data f catalog u)
    (Eventually.of_forall fun t ↦ (catalog u.1.1).boundary_lift u.1.2
      (materialShoreOutgoingParam u.2 t))
  obtain ⟨a⟩ := (P.nonempty_crossingBankLabel_iff f).mpr hpFront
  let b := P.crossing.radius / 2
  have hb : 0 < b := half_pos P.crossing.radius_pos
  have hbr : b < P.crossing.radius := half_lt_self P.crossing.radius_pos
  let z := P.crossingBankCenter f hb hbr a
  exact ⟨⟨z,hpFront⟩,rfl,P.tendsto_catalogShore_at_crossingBank α data f catalog hb hbr a u hu⟩

include data P in
set_option maxHeartbeats 600000 in
/-- Exactly the two original signed rays bounding the selected quadrant
give admissible catalogue ports at that crossing. Every such port has
the whole outgoing lift limit at the chosen lifted boundary point. -/
public theorem exists_crossing_catalogShore_limitFiber_equiv [T2Space M] [Finite ι]
    [Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))]
    (hCarrier : (⋃ e : Edge, periodicGraphClosedEdge Γ q e) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I)
    (hp : p ∈ periodicGraphVertices Γ q) (z : MaterialCutOpen A) (hz : z.project.val = p) :
    Nonempty (Bool ≃ {u : Shore × Bool // periodicEdgeEndpoint Γ q (port u) = p ∧
      Tendsto (fun t : I° ↦ (catalog u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t))
        N₀ (𝓝 z)}) := by
  let b := P.crossing.radius / 2
  have hb : 0 < b := half_pos P.crossing.radius_pos
  have hbr : b < P.crossing.radius := half_lt_self P.crossing.radius_pos
  obtain ⟨a,ha⟩ := P.exists_crossingBankCenter_eq_of_project f hb hbr z hz
  let B := P.crossingBanks f b hb hbr.le
  obtain ⟨E,hE⟩ := P.exists_refinedCrossingBank_endpoint_germ_limits data hCarrier hp f hb hbr a
  let Ports := {u : Shore × Bool // periodicEdgeEndpoint Γ q (port u) = p}
  let Rays := {s : Bool × Bool // crossingRayBounds a.val s}
  let read (u : Ports) := E.symm ⟨port u.val,u.property⟩
  have hBounds (u : Ports) : crossingRayBounds a.val (read u) := by
    obtain ⟨η,hη,hη1,hTail,_⟩ := hE (read u)
    let V (t : I°) := (catalog u.val.1.1).lift u.val.1.2 (materialShoreOutgoingParam u.val.2 t)
    have hN : ∀ᶠ t in N₀, (V t).project.val ∈ B.window :=
      (u.property ▸ tendsto_catalogShore_project α data f catalog u.val).eventually
        (B.isOpen_window.mem_nhds B.mem_window)
    have hSmall : ∀ᶠ t : I° in N₀, t.val < η := tendsto_comap.eventually (Iio_mem_nhds hη)
    let _ : NeBot N₀ := materialShoreOutgoingFilter_neBot
    obtain ⟨t,ht,htη⟩ := (hN.and hSmall).exists
    let t' : ↥(Ioo (0 : ℝ) η) := ⟨t.val,t.property.1,htη⟩
    have htQ : (V t).project.val ∈ closure (B.bank a) := by
      let _ := P.subsingleton_crossingBankLabel f
      obtain ⟨a',ha',_⟩ := (V t).side.existsUnique_isOn_bank B ht
      have hOn : (V t).side.IsOn (B.bank a) := Subsingleton.elim a' a ▸ ha'
      exact (V t).side.mem_closure_of_isOn hOn
    apply (hTail t').mp
    have hr : (E (read u)).val = port u.val := congrArg Subtype.val (E.apply_symm_apply _)
    rw [hr]
    change path (port u.val) (MaterialCutOpen.openUnitParam t) ∈ closure (B.bank a)
    rw [← outgoing_project_eq_directedPath α f catalog u.val t]
    exact htQ
  let toRay (u : Ports) : Rays := ⟨read u,hBounds u⟩
  have hInject : Injective toRay := by
    rintro ⟨⟨⟨d,l⟩,s⟩,hd⟩ ⟨⟨⟨e,k⟩,t⟩,he⟩ h
    have heq := congrArg Subtype.val (E.symm.injective (congrArg Subtype.val h))
    have hdE : d = e := congrArg Prod.fst heq
    have hsT : s = t := congrArg Prod.snd heq
    subst e t
    let _ : Subsingleton (Label d) := subsingleton_label_of_original α (q := q) f d (P.crossingPort_is_original α data (d,s) hd)
    have hk : k = l := Subsingleton.elim _ _
    subst k
    rfl
  have hSurject : Surjective toRay := by
    intro s
    let d := (E s.val).val
    have hd : periodicEdgeEndpoint Γ q d = p := (E s.val).property
    have hOrig := P.crossingPort_is_original α data d hd
    obtain ⟨η,hη,hη1,hTail,_⟩ := hE s.val
    let t : ↥(Ioo (0 : ℝ) η) := ⟨η/2,half_pos hη,half_lt_self hη⟩
    let t' : I° := ⟨t.val,t.property.1,t.property.2.trans_le hη1⟩
    let x := path d (MaterialCutOpen.openUnitParam t')
    have hxBank : x ∈ closure (B.bank a) := (hTail t).mpr s.property
    have hxEdge : x ∈ periodicGraphOpenEdge Γ q d.1 := directedPath_mem_openEdge α data d t'
    have hSub : B.bank a ⊆ connectedComponentIn _ (F.representative f).val :=
      (P.crossingBank_eq_window_inter_face f hb hbr.le a).trans_subset
        (inter_subset_right.trans sdiff_subset)
    let l : Label d.1 := ⟨none,⟨hOrig,x,hxEdge,closure_mono hSub hxBank⟩⟩
    let u : Ports := ⟨(⟨d.1,l⟩,d.2),hd⟩
    refine ⟨u,Subtype.ext ?_⟩
    exact E.symm_apply_apply s.val
  let rayIndex : Bool ≃ Rays :=
    { toFun := fun k ↦ if k then ⟨(true,a.val.2),Or.inr rfl⟩ else ⟨(false,a.val.1),Or.inl rfl⟩
      invFun := fun s ↦ s.val.1
      left_inv := fun k ↦ by cases k <;> rfl
      right_inv := by
        rintro ⟨s,hs⟩
        rcases hs with hs | hs <;> subst s <;> rfl }
  let e : Bool ≃ Ports := rayIndex.trans (Equiv.ofBijective toRay ⟨hInject,hSurject⟩).symm
  refine ⟨e.trans (Equiv.subtypeEquivRight (fun u ↦ ?_))⟩
  constructor
  · intro hu
    exact ⟨hu,ha ▸ P.tendsto_catalogShore_at_crossingBank α data f catalog hb hbr a u hu⟩
  · exact And.left

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement.FinalCrossingPatch
