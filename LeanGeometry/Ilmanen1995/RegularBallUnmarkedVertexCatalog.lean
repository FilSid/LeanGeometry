module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalogSections
public import LeanGeometry.Ilmanen1995.MaterialBoundaryShoreExtensions
public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedVertexBankLimits
import all LeanGeometry.Ilmanen1995.RegularBallUnmarkedVertexBankLimits
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels

/-! # Catalogue limits at an unmarked original vertex -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

namespace UnmarkedVertexBankChart

variable {M : Type*} [TopologicalSpace M] {A G : Set M} {x : M}

/-- The actual single bank chart determines the lift limit for any
path with the given physical endpoint. -/
public theorem tendsto_of_tendsto_project (B : UnmarkedVertexBankChart A G x)
    {X : Type*} {l : Filter X} {u : X → MaterialCutOpen A} (z : MaterialCutOpen A)
    (hz : z.project.val = x) (hu : Tendsto (fun t ↦ (u t).project.val) l (𝓝 x)) :
    Tendsto u l (𝓝 z) := by
  have h0 : (0 : ℝ) ∈ Ioo (-B.radius) B.radius :=
    ⟨neg_neg_of_pos B.radius_pos,B.radius_pos⟩
  have hx := (congrArg (fun y : M ↦ y ∈ B.window ∩ G ∩ closure B.shore) B.center).mp
    (B.axis_mem_window_graph_closure_shore h0)
  have hzW : z.project.val ∈ B.window := hz.symm ▸ hx.1.1
  have hzQ : z.project.val ∈ closure B.shore := hz.symm ▸ hx.2
  let banks := B.centeredAt hzW hzQ
  have hUnique : z = (⟨z.project,MaterialBankGerm.ofBank banks ()⟩ : MaterialCutOpen A) := by
    let e := MaterialCutOpen.projectFiberEquivBank z.project banks
    have he : (⟨z,rfl⟩ : {p : MaterialCutOpen A // p.project = z.project}) = e.symm () :=
      e.injective (Subsingleton.elim _ _)
    exact (congrArg Subtype.val he).trans (MaterialCutOpen.projectFiberEquivBank_symm_apply _ _ _)
  have hP : Tendsto (MaterialCutOpen.project ∘ u) l (𝓝 z.project) := by
    apply tendsto_subtype_rng.mpr
    simpa only [Function.comp_apply,hz] using hu
  have hOn : ∀ᶠ t in l, (u t).side.IsOn (banks.banks.bank ()) := by
    have hW := hu.eventually (banks.banks.isOpen_window.mem_nhds hx.1.1)
    filter_upwards [hW] with t ht
    change (u t).side.IsOn B.shore
    apply MaterialBankGerm.isOn_mono
      ((MaterialBankGerm.isOn_inter_nhds_iff (banks.banks.isOpen_window.mem_nhds ht)).mpr
        (u t).side.isOn_face)
    intro y hy
    have h : y ∈ B.window ∩ A := ⟨hy.2,hy.1⟩
    rw [B.face_eq] at h
    exact h
  exact hUnique.symm ▸ MaterialCutOpen.tendsto_of_eventually_on_centered_bank
    z.project banks () hP hOn

end UnmarkedVertexBankChart

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
  {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {m : ι ⊕ F.Cut → ℕ}
  {q : ∀ k : ι ⊕ F.Cut, Fin (m k+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V m q)

local notation "Edge" => Σ k, Fin (m k)
local notation "Γ" => Sum.elim α F.path
local notation "A" => MaterialFaceSlitFamily.finalFace F f
local notation "Shore" => MaterialFaceSlitFamily.RefinedBoundaryOpenShore F α q f
local notation "Label" => MaterialFaceSlitFamily.RefinedOpenShoreLabel F α q f


include D data in
omit [T2Space M] [Finite ι] in
private theorem endpoint_is_original {x : M} (hNo : x ∉ F.closedFaceSlits f)
    (u : Shore × Bool) (hu : periodicEdgeEndpoint Γ q (u.1.1,u.2) = x) :
    ∃ k : ι, u.1.1.1 = Sum.inl k := by
  rcases u with ⟨⟨⟨k,j⟩,⟨l,hl⟩⟩,b⟩
  cases l with
  | none => exact hl.1
  | some s =>
    obtain ⟨a,ha⟩ := hl
    change k = Sum.inr (⟨f,a⟩ : F.Cut) at ha
    subst k
    have hx : x ∈ periodicGraphClosedEdge Γ q ⟨Sum.inr ⟨f,a⟩,j⟩ := by
      rw [← data.directedPath_range (⟨Sum.inr ⟨f,a⟩,j⟩,b)]
      exact ⟨0,(data.directedPath_start (⟨Sum.inr ⟨f,a⟩,j⟩,b)).trans hu⟩
    exact (hNo (mem_iUnion.mpr ⟨a,(data.cover (Sum.inr ⟨f,a⟩)).symm ▸
      mem_iUnion.mpr ⟨j,hx⟩⟩)).elim

include D data in
omit [T2Space M] [Finite ι] in
private theorem tendsto_catalog_projection (C : ∀ e : Edge, MaterialOpenEdgeLiftCatalog A
      (fun t : ↥I° ↦ periodicGraphEdgePath Γ q e t.val) (Label e)) (u : Shore × Bool) :
    Tendsto (fun t : I° ↦ ((C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)).project.val)
      N₀ (𝓝 (periodicEdgeEndpoint Γ q (u.1.1,u.2))) := by
  let path := slitDirectedEdgePath (materialSlitEdgePath Γ q) (u.1.1,u.2)
  have hAt (t : I°) :
      ((C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)).project.val =
        path (MaterialCutOpen.openUnitParam t) := by
    rw [(C u.1.1).project_lift]
    rcases u with ⟨s,b⟩
    cases b
    · rfl
    · change materialSlitEdgePath Γ q s.1
        (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam true t)) = _
      rw [openUnitParam_materialShoreOutgoingParam_true]
      rfl
  simp only [hAt]
  have hParam : Tendsto MaterialCutOpen.openUnitParam N₀ (𝓝 (0 : I)) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_comap
  rw [← data.directedPath_start (u.1.1,u.2)]
  exact ((data.directedPath_embedding (u.1.1,u.2)).continuous.tendsto (0 : I)).comp hParam

set_option maxHeartbeats 800000 in
include D data in
/-- At an actual unmarked regular original vertex of the common graph,
every admissible catalogue endpoint converges to the chosen face's
single bank and there are exactly two such endpoints. The catalogue
retains every edge of the graph, including slits of other faces. -/
public theorem exists_unmarked_vertex_catalog_limits (hr : 0 ≤ r)
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (i : Option (Fin D.n)) (hC2 : ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0)
    (hNo : x ∉ F.closedFaceSlits f)
    (hOld : (⋃ k, α k '' I) = D.graph)
    (hVertex : x ∈ periodicGraphVertices Γ q) (C : ∀ e : Edge, MaterialOpenEdgeLiftCatalog A
      (fun t : ↥I° ↦ periodicGraphEdgePath Γ q e t.val) (Label e))
    (z : ↥(MaterialCutOpen.boundary A)) (hz : z.val.project.val = x) :
    let lift (u : Shore × Bool) (t : I°) := (C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)
    (∀ u : Shore × Bool, periodicEdgeEndpoint Γ q (u.1.1,u.2) = x →
      Tendsto (lift u) N₀ (𝓝 z.val)) ∧
    Nonempty (Bool ≃ {u : Shore × Bool // periodicEdgeEndpoint Γ q (u.1.1,u.2) = x ∧
      Tendsto (lift u) N₀ (𝓝 z.val)}) := by
  classical
  intro lift
  obtain ⟨B,_,_,_,_,ports,hPorts,hTail⟩ := D.exists_unmarked_original_vertex_bank_limits
    hr F f j hChart i hC2 hx hi hOnly hNo data hOld hVertex
  let Orig := Σ k : ι, Fin (m (.inl k))
  let emb (e : Orig) : Edge := ⟨.inl e.1,e.2⟩
  have hEmb : Injective emb := by
    rintro ⟨a,ai⟩ ⟨b,bi⟩ h
    change (⟨Sum.inl a,ai⟩ : Edge) = ⟨Sum.inl b,bi⟩ at h
    have hAB : a = b := Sum.inl.inj (congrArg Sigma.fst h)
    subst b
    exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h).2
  let End := {u : Shore × Bool // periodicEdgeEndpoint Γ q (u.1.1,u.2) = x}
  have hLimit (u : Shore × Bool) (hu : periodicEdgeEndpoint Γ q (u.1.1,u.2) = x) :
      Tendsto (lift u) N₀ (𝓝 z.val) :=
    B.tendsto_of_tendsto_project z.val hz (hu ▸ tendsto_catalog_projection D F f data C u)
  refine ⟨hLimit,?_⟩
  have hIncident (s : Bool) : ∃ y ∈ periodicGraphOpenEdge Γ q (emb (ports s).val.1),
      y ∈ closure (connectedComponentIn U (F.representative f).val) := by
    obtain ⟨η,hη,hη1,L,_,hRead,_⟩ := hTail s
    let t : Ioo (0 : ℝ) η := ⟨η/2,half_pos hη,half_lt_self hη⟩
    let u : I° := ⟨t.val,t.property.1,t.property.2.trans_le hη1⟩
    let edge := emb (ports s).val.1
    let b := (ports s).val.2
    let v := materialShoreOutgoingParam b u
    have hMat : (L t).project.val = periodicGraphEdgePath Γ q edge v.val := by
      refine (hRead t).1.trans ?_
      change slitDirectedEdgePath (materialSlitEdgePath Γ q) (edge,b)
        (MaterialCutOpen.openUnitParam u) = materialSlitEdgePath Γ q edge
          (MaterialCutOpen.openUnitParam (materialShoreOutgoingParam b u))
      cases b
      · rfl
      · rw [openUnitParam_materialShoreOutgoingParam_true]
        rfl
    refine ⟨(L t).project.val,?_ ,closure_mono (show A ⊆ connectedComponentIn U _ from
      sdiff_subset) (L t).project.property⟩
    rw [hMat,← data.interior edge]
    exact mem_image_of_mem _ v.property
  let l (s : Bool) : Label (emb (ports s).val.1) :=
    ⟨none,⟨⟨(ports s).val.1.1,rfl⟩,hIncident s⟩⟩
  let fn (s : Bool) : End := ⟨(⟨emb (ports s).val.1,l s⟩,(ports s).val.2),hPorts s⟩
  have hFn : Bijective fn := by
    constructor
    · intro s t hst
      apply ports.injective
      apply Subtype.ext
      have hEdge := congrArg (fun u : End ↦ u.val.1.1) hst
      have hFlag := congrArg (fun u : End ↦ u.val.2) hst
      exact Prod.ext (hEmb hEdge) hFlag
    · rintro ⟨⟨⟨⟨k,a⟩,l₀⟩,b⟩,hb⟩
      obtain ⟨k₀,hk₀⟩ := endpoint_is_original D F f data hNo
        (⟨⟨k,a⟩,l₀⟩,b) hb
      change k = Sum.inl k₀ at hk₀
      subst k
      let u : {d : Orig × Bool // periodicEdgeEndpoint α (fun k ↦ q (.inl k)) d = x} :=
        ⟨(⟨k₀,a⟩,b),hb⟩
      obtain ⟨s,hs⟩ := ports.surjective u
      have hE : emb (ports s).val.1 = ⟨Sum.inl k₀,a⟩ := congrArg
        (fun d => emb d.val.1) hs
      have hB : (ports s).val.2 = b := congrArg (fun d => d.val.2) hs
      have hLabel : (⟨emb (ports s).val.1,l s⟩ : Shore) = ⟨⟨Sum.inl k₀,a⟩,l₀⟩ := by
        apply Sigma.ext hE
        apply (Subtype.heq_iff_coe_eq (fun b ↦ Iff.of_eq
          (congrArg (fun e : Edge ↦ F.RefinedOpenShoreAdmissible α q f e b) hE))).mpr
        have hNone (l₁ : Label ⟨Sum.inl k₀,a⟩) : l₁.val = none := by
          rcases l₁ with ⟨sgn,hsgn⟩
          cases sgn with
          | none => rfl
          | some sgn =>
            obtain ⟨k,hk⟩ := hsgn
            exact (Sum.inl_ne_inr hk).elim
        exact (hNone l₀).symm
      exact ⟨s,Subtype.ext (Prod.ext hLabel hB)⟩
  let E : End ≃ {u : Shore × Bool // periodicEdgeEndpoint Γ q (u.1.1,u.2) = x ∧
      Tendsto (lift u) N₀ (𝓝 z.val)} :=
    { toFun u := ⟨u.val,u.property,hLimit u.val u.property⟩
      invFun u := ⟨u.val,u.property.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨(Equiv.ofBijective fn hFn).trans E⟩

end RegularBallCoordinateArrangement
end LeanGeometry.Ilmanen1995
