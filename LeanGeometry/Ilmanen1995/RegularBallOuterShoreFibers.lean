module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalog
public import LeanGeometry.Ilmanen1995.RegularBallIndexedBoundaryOpenEdgeCatalogScores
import LeanGeometry.Ilmanen1995.RegularBallComponentBoundary
import all LeanGeometry.Ilmanen1995.RegularBallOriginalEdgeGermLiftIncidence

/-! # Actual outer shore multiplicities of the material cut -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Set

variable {M ι : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {m : ι ⊕ F.Cut → ℕ} (q : ∀ i, Fin (m i+1) → ℝ)

/-- A refined physical slit has exactly its two signed visits in the
global catalogue, both in the actual owner face. -/
public theorem exists_actualSlit_shoreFiberEquiv
    (c : F.Cut) (j : Fin (m (Sum.inr c))) :
    ∃ e : (Σ f, F.RefinedOpenShoreLabel α q f ⟨Sum.inr c,j⟩) ≃ Bool,
      ∀ v, v.1 = c.1 ∧ v.2.val = some (e v) := by
  classical
  let X := Σ f, F.RefinedOpenShoreLabel α q f ⟨Sum.inr c,j⟩
  have hDescribe (v : X) : ∃ s : Bool, v.1 = c.1 ∧ v.2.val = some s := by
    rcases v with ⟨f,⟨b,hb⟩⟩
    cases b with
    | none =>
      obtain ⟨⟨i,hi⟩,_⟩ := hb
      exact (Sum.inr_ne_inl (show (Sum.inr c : ι ⊕ F.Cut) = Sum.inl i from hi)).elim
    | some s =>
      obtain ⟨k,hk⟩ := hb
      exact ⟨s,(congrArg Sigma.fst (Sum.inr.inj hk)).symm,rfl⟩
  let p (v : X) := v.2.val.getD false
  have hRead (v : X) : v.1 = c.1 ∧ v.2.val = some (p v) := by
    obtain ⟨s,hf,hs⟩ := hDescribe v
    refine ⟨hf,?_⟩
    change v.2.val = some (v.2.val.getD false)
    rw [hs]
    rfl
  have hInject : Injective p := by
    rintro ⟨f,v⟩ ⟨g,w⟩ h
    have hfg := (hRead ⟨f,v⟩).1.trans (hRead ⟨g,w⟩).1.symm
    change f = g at hfg
    subst g
    have he : v.val = w.val :=
      (hRead ⟨f,v⟩).2.trans ((congrArg some h).trans (hRead ⟨f,w⟩).2.symm)
    exact congrArg (Sigma.mk f) (Subtype.ext he)
  have hSurj : Surjective p := by
    intro b
    exact ⟨⟨c.1,⟨some b,⟨c.2,rfl⟩⟩⟩,rfl⟩
  exact ⟨Equiv.ofBijective p ⟨hInject,hSurj⟩,hRead⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology

local notation "Plane" => ℝ × ℝ
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

private theorem mem_closure_arrangementRegion_of_boundary_score_nonpos
    (hr : 0 ≤ r) {x : M} (hx : D.score none x ≤ 0) : x ∈ closure (S.position ⁻¹' Metric.ball y r \ D.graph) := by
  rw [D.closure_open_materialFaceRegion_eq_closure_ball]
  rcases lt_or_eq_of_le hx with hNeg | hZero
  · exact subset_closure ((D.mem_openBall_iff_boundary_score_neg hr x).mpr hNeg)
  · obtain ⟨e,b,hb,hxE,hOrigin,hT,hScore,_⟩ := D.exists_regular_score_material_chart none hZero
    let R := Ioo (-b) (0 : ℝ) ×ˢ Ioo (-b) b
    have hRT : R ⊆ e.target := by
      rw [hT]
      exact prod_mono (Ioo_subset_Ioo_right hb.le) Subset.rfl
    have hR0 : (0 : Plane) ∈ closure R := by
      rw [show R = Ioo (-b) (0 : ℝ) ×ˢ Ioo (-b) b from rfl,closure_prod_eq,
        closure_Ioo (neg_neg_of_pos hb).ne]
      exact ⟨⟨neg_nonpos.mpr hb.le,le_rfl⟩,subset_closure ⟨neg_neg_of_pos hb,hb⟩⟩
    have h0T : (0 : Plane) ∈ e.target := hOrigin ▸ e.map_source hxE
    have h0 := mem_closure_image (e.symm.continuousAt h0T) hR0
    rw [← hOrigin,e.left_inv hxE] at h0
    apply closure_mono _ h0
    rintro _ ⟨z,hz,rfl⟩
    have hs := hScore (e.map_target (hRT hz))
    change D.score none (e.symm z) = (e (e.symm z)).1 at hs
    rw [e.right_inv (hRT hz)] at hs
    exact (D.mem_openBall_iff_boundary_score_neg hr _).mpr (hs.symm ▸ hz.1.2)

variable {G : ι → Set M} (owner : ι → Option (Fin D.n))
  (hOwner : ∀ i, G i ⊆ {x | D.score (owner i) x = 0})
  (hScoreCover : ∀ l, {x | D.score l x = 0} ⊆ ⋃ i : {i // owner i = l}, G i.val)
  {γ : ι → ℝ → M} {a b : ι → ℝ} {n : ι → ℕ}
  {p : ∀ i, Fin (n i+1) → ℝ} (graph : MaterialPeriodicSubdivision γ a b G n p)
  (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  {V : Set M} {m : (Σ i : ι, Fin (n i)) ⊕ F.Cut → ℕ}
  {q : ∀ i : (Σ j : ι, Fin (n j)) ⊕ F.Cut, Fin (m i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)

local notation "O" => Σ i, Fin (n i)
local notation "α" => periodicGraphEdgePath γ p
local notation "Γ" => Sum.elim α F.path

include hOwner hScoreCover graph data in
set_option maxHeartbeats 300000 in
/-- In the actual global catalogue a sphere edge has one visit, an
auxiliary divider inside the ball has one visit on each signed score
side, and an auxiliary edge outside the closed cut has no visit.
Each visit has the stated label of its actual incident material face. -/
public theorem actualOriginal_shoreFiber (hr : 0 ≤ r)
    (d : O) (j : Fin (m (Sum.inl d))) (t : I°) :
    let e : (Σ i : O ⊕ F.Cut, Fin (m i)) := ⟨Sum.inl d,j⟩
    let x := periodicGraphEdgePath Γ q e t.val
    let X : Type _ := Σ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph), F.RefinedOpenShoreLabel α q f e
    (D.score none x ≤ (0 : ℝ) →
      ∃ label : X ≃ {s : Bool // owner d.1 = none → s = false},
        ∀ (v : X), x ∈ closure (F.finalFace v.1) ∧
          D.faceScoreSide (F.representative v.1).val (owner d.1) =
            if (label v).val then 1 else -1) ∧
    ((0 : ℝ) < D.score none x → IsEmpty X) := by
  intro e x X
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let P (u : I°) := periodicGraphEdgePath Γ q e u.val
  have hU : IsOpen (S.position ⁻¹' Metric.ball y r \ D.graph) := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hClosure (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) : closure (F.finalFace f) =
      closure (connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val) :=
    F.closure_finalFace f hU.connectedComponentIn
  have hPath : Continuous P := by
    let into (u : I°) : unitInterval := ⟨u.val,Ioo_subset_Icc_self u.property⟩
    exact (data.embed e).continuous.comp (continuous_subtype_val.subtype_mk
      (fun u : I° ↦ (into u).property))
  have hEdge (u : I°) : P u ∈ periodicGraphOpenEdge Γ q e :=
    data.interior e ▸ mem_image_of_mem _ u.property
  have hActive (u : I°) : D.score (owner d.1) (P u) = 0 ∧
      ∀ l, l ≠ owner d.1 → D.score l (P u) ≠ 0 :=
    D.active_score_on_indexed_common_refined_original_edge owner hOwner hScoreCover graph F data d j (hEdge u)
  let : ConnectedSpace ↥I° := Subtype.connectedSpace (isConnected_Ioo (show (0 : ℝ) < 1 from zero_lt_one))
  have hIn (v : X) : x ∈ closure (F.finalFace v.1) := by
    let lab := F.refinedOpenShoreLabelOriginalEquiv α q v.1 d j
    obtain ⟨z,hz,hzC⟩ := (lab v.2).property
    obtain ⟨s,hs,hsz⟩ := (data.interior e).symm ▸ hz
    have hsC : P ⟨s,hs⟩ ∈
        closure (connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative v.1).val) := by
      change periodicGraphEdgePath Γ q e s ∈ _
      rwa [hsz]
    rw [hClosure]
    exact D.originalFace_incidence_along_regular_path hr F v.1 hPath (owner d.1)
      (fun u ↦ (hActive u).1) (fun u ↦ (hActive u).2) ⟨s,hs⟩ hsC t
  let Y := {f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) // x ∈ closure (F.finalFace f)}
  let toFace (v : X) : Y := ⟨v.1,hIn v⟩
  have hB : Bijective toFace := by
    constructor
    · rintro ⟨f,v⟩ ⟨g,w⟩ he
      have hfg : f = g := congrArg Subtype.val he
      subst g
      let eq := F.refinedOpenShoreLabelOriginalEquiv α q f d j
      have hEq : eq v = eq w := Subtype.ext (Subsingleton.elim _ _)
      exact congrArg (Sigma.mk f) (eq.injective hEq)
    · rintro ⟨f,hf⟩
      let eq := F.refinedOpenShoreLabelOriginalEquiv α q f d j
      let v := eq.symm ⟨(),⟨x,hEdge t,hClosure f ▸ hf⟩⟩
      exact ⟨⟨f,v⟩,rfl⟩
  constructor
  · intro h
    obtain ⟨label,hRead⟩ := D.exists_originalEdge_faceIncidence_equiv hr F
      (D.mem_closure_arrangementRegion_of_boundary_score_nonpos hr h)
      (owner d.1) (hActive t).1 (hActive t).2
    exact ⟨(Equiv.ofBijective toFace hB).trans label,fun v ↦ ⟨hIn v,hRead (toFace v)⟩⟩
  · intro h
    have hNonpos : (S.position ⁻¹' Metric.ball y r \ D.graph) ⊆ D.score none ⁻¹' Iic (0 : ℝ) :=
      fun z hz ↦ ((D.mem_openBall_iff_boundary_score_neg hr z).mp hz.1).le
    refine ⟨fun v ↦ (not_lt_of_ge ?_) h⟩
    exact closure_minimal hNonpos (isClosed_Iic.preimage (D.continuous_score none))
      (closure_mono (show F.finalFace v.1 ⊆ (S.position ⁻¹' Metric.ball y r \ D.graph) from sdiff_subset.trans (connectedComponentIn_subset _ _))
        (hIn v))

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
