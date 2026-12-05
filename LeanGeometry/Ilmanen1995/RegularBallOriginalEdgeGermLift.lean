module

public import LeanGeometry.Ilmanen1995.RegularBallOriginalBankBasis
public import LeanGeometry.Ilmanen1995.MaterialCutOpenTopology
public import LeanGeometry.Ilmanen1995.MaterialCommonSlitSubdivision

/-! # The intrinsic lift of a regular original open edge -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Filter Function Set Topology
open scoped ContDiff Topology Classical

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph
local notation "C" => fun (F : MaterialFaceSlitFamily U) f ↦ connectedComponentIn U (Subtype.val (MaterialFaceSlitFamily.representative F f))

/-- A point on the open interior of a jointly subdivided original edge
misses all the closed slit carriers, including slit endpoints on the
same edge before subdivision. -/
public theorem not_mem_closedSlitCarrier_of_mem_refinedOriginalOpenEdge
    {ι : Type*} (F : MaterialFaceSlitFamily U) {α : ι → ℝ → M} {V : Set M}
    {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
    (k : ι) (d : Fin (n (Sum.inl k))) {x : M}
    (hx : x ∈ periodicGraphOpenEdge (Sum.elim α F.path) p ⟨Sum.inl k,d⟩) :
    x ∉ ⋃ e : F.Cut, F.path e '' I := by
  intro h
  obtain ⟨e,he⟩ := mem_iUnion.mp h
  have hCov := data.cover (Sum.inr e)
  change F.path e '' I = _ at hCov
  rw [hCov] at he
  obtain ⟨j,hj⟩ := mem_iUnion.mp he
  have hne : (⟨Sum.inl k,d⟩ : Σ i, Fin (n i)) ≠ ⟨Sum.inr e,j⟩ :=
    fun h ↦ Sum.inl_ne_inr (congrArg (fun e : Σ i, Fin (n i) ↦ e.1) h)
  exact disjoint_left.mp (data.avoids_other _ _ hne) hx hj

private theorem originalEdge_unit_centered (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing (F.chart f '' C F f) (F.cuts f))
    {x : M} (hx : x ∈ closure (C F f)) (i : Option (Fin D.n))
    (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0)
    (hNo : x ∉ ⋃ e : F.Cut, F.path e '' I) :
    Nonempty (MaterialCenteredBankFamily (F.finalFace f) x Unit) := by
  have hNoFace : x ∉ F.closedFaceSlits f := by
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact hNo (mem_iUnion.mpr ⟨⟨f,k⟩,hk⟩)
  simpa only [ite_eq_right hNoFace] using
    D.exists_centered_finalFace_banks_of_one_active_score hr hC2 F f j hChart hMin hx i hi hOnly

/-- At a smooth point of the original edge off the closed slits, an
incident actual final face has exactly one boundary side germ. On any
sufficiently small neighborhood it is the positive side of the fixed
score signed by the original face. -/
public theorem existsUnique_originalEdge_faceGerm (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing (F.chart f '' C F f) (F.cuts f))
    {x : M} (hx : x ∈ closure (C F f)) (i : Option (Fin D.n))
    (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0)
    (hNo : x ∉ ⋃ e : F.Cut, F.path e '' I) :
    ∃! g : MaterialBankGerm (F.finalFace f) x,
      g.IsOn {z | 0 < D.faceScoreSide (F.representative f).val i * D.score i z} := by
  obtain ⟨B⟩ := D.originalEdge_unit_centered hr hC2 F f j hChart hMin hx i hi hOnly hNo
  let g := MaterialBankGerm.ofBank B ()
  have hS : F.finalFace f ⊆ {z | 0 < D.faceScoreSide (F.representative f).val i * D.score i z} :=
    fun _ hz ↦ D.faceScoreSide_mul_pos hz.1 i
  refine ⟨g,MaterialBankGerm.isOn_mono g.isOn_face hS,fun k _ ↦ ?_⟩
  obtain ⟨s,hs⟩ := (MaterialBankGerm.equivBank B).surjective k
  cases s
  exact hs.symm

/-- Read a single incident face along its true normalized original
subedge. Every open-edge parameter has exactly one point above it in
the cut-open material face, and these points form a continuous section
with the same fixed signed score throughout the subedge. -/
public theorem exists_originalEdge_germLift (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing (F.chart f '' C F f) (F.cuts f))
    {ι : Type*} {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
    (k : ι) (d : Fin (n (Sum.inl k))) (i : Option (Fin D.n)) :
    let path := periodicGraphEdgePath (Sum.elim α F.path) p ⟨Sum.inl k,d⟩
    (∀ t : I°, path t.val ∈ closure (C F f)) →
    (∀ t : I°, D.score i (path t.val) = 0) →
    (∀ t : I°, ∀ l, l ≠ i → D.score l (path t.val) ≠ 0) →
    ∃ γ : I° → MaterialCutOpen (F.finalFace f), Continuous γ ∧
      (∀ t, (γ t).project.val = path t.val) ∧
      (∀ (t : I°) (z : MaterialCutOpen (F.finalFace f)),
        z.project.val = path t.val → z = γ t) ∧
      ∀ t, (γ t).project.val ∈ frontier (F.finalFace f) ∧
        (γ t).side.IsOn {z | 0 < D.faceScoreSide (F.representative f).val i * D.score i z} := by
  intro path hIncident hActive hOnly
  let A := F.finalFace f
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hClose (t : I°) : path t.val ∈ closure A :=
    (F.closure_finalFace f hU.connectedComponentIn).symm ▸ hIncident t
  have hNo (t : I°) : path t.val ∉ ⋃ e : F.Cut, F.path e '' I := by
    apply D.not_mem_closedSlitCarrier_of_mem_refinedOriginalOpenEdge F data k d
    rw [← data.interior]
    exact mem_image_of_mem _ t.property
  have hLocal (t : I°) : Nonempty (MaterialCenteredBankFamily A (path t.val) Unit) :=
    D.originalEdge_unit_centered hr hC2 F f j hChart hMin (hIncident t) i (hActive t) (hOnly t) (hNo t)
  let B (t : I°) := Classical.choice (hLocal t)
  let q (t : I°) : ↥(closure A) := ⟨path t.val,hClose t⟩
  let γ (t : I°) : MaterialCutOpen A := ⟨q t,MaterialBankGerm.ofBank (B t) ()⟩
  have hγ (t : I°) (z : MaterialCutOpen A) (hz : z.project = q t) : z = γ t := by
    have hEq := (MaterialCutOpen.projectFiberEquivBank (q t) (B t)).symm.surjective ⟨z,hz⟩
    obtain ⟨s,hs⟩ := hEq
    cases s
    exact (congrArg Subtype.val hs).symm.trans (MaterialCutOpen.projectFiberEquivBank_symm_apply _ _ _)
  have hPath : Continuous (fun t : I° ↦ path t.val) := by
    let u (t : I°) : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩
    have hu : Continuous u := continuous_subtype_val.subtype_mk _
    exact (data.embed ⟨Sum.inl k,d⟩).continuous.comp hu
  have hq : Continuous q := hPath.subtype_mk _
  refine ⟨γ,?_,fun _ ↦ rfl,fun t z hz ↦ hγ t z (Subtype.ext hz),?_⟩
  · rw [continuous_def]
    intro W hW
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    let N := MaterialCutOpen.sideGermNeighborhood (q t) (B t)
    have hFiber : MaterialCutOpen.project (A := A) ⁻¹' {q t} ⊆ W :=
      fun z hz ↦ hγ t z hz ▸ ht
    obtain ⟨W',hW',ht',hSub⟩ := N.exists_window_preimage_subset hW hFiber
    exact mem_of_superset ((hW'.preimage hq).mem_nhds ht') (fun s hs ↦ hSub hs)
  · intro t
    have hG : path t.val ∈ D.graph := mem_iUnion.mpr ⟨i,hActive t⟩
    have hNA : path t.val ∉ A :=
      fun h ↦ (connectedComponentIn_subset U _ h.1).2 hG
    have hFront : path t.val ∈ frontier A := ⟨hClose t,fun h ↦ hNA (interior_subset h)⟩
    exact ⟨hFront,MaterialBankGerm.isOn_mono (γ t).side.isOn_face
      (fun _ hz ↦ D.faceScoreSide_mul_pos hz.1 i)⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
