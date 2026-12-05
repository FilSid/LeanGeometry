module

public import LeanGeometry.Ilmanen1995.RegularBallOriginalEdgeGermLift
import all LeanGeometry.Ilmanen1995.RegularBallFaceSectors
import all LeanGeometry.Ilmanen1995.MaterialArrangementComponents
import Mathlib.Tactic.Linarith

/-! # The actual face labels adjacent to a smooth original edge -/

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


private theorem exists_regular_score_material_chart
    {x : M} (i : Option (Fin D.n)) (hi : D.score i x = 0) :
    ∃ (e : OpenPartialHomeomorph M Plane) (b : ℝ), 0 < b ∧ x ∈ e.source ∧ e x = 0 ∧
      e.target = Ioo (-b) b ×ˢ Ioo (-b) b ∧
      EqOn (D.score i) (Prod.fst ∘ e) e.source ∧
      ∀ k, D.score k x ≠ 0 → ∀ z ∈ e.source, 0 < D.faceScoreSide x k * D.score k z := by
  obtain ⟨j,hj⟩ := S.cover x
  let a := S.charts j
  have hrep (z : M) (hz : z ∈ a.source) : S.inverse j (a z) = z :=
    (S.inverse_eq j (a.map_source hz)).trans (a.left_inv hz)
  obtain ⟨G,hG⟩ := exists_linear_transverse_to_covector (D.regular j x hj i hi)
  let f := D.score i ∘ S.inverse j
  have hIndep : LinearIndependent ℝ ![fderiv ℝ f (a x), fderiv ℝ G (a x)] := by
    rw [G.hasFDerivAt.fderiv]
    exact hG
  obtain ⟨e,b,hb,hxE,hBox,h0,hSource,hCoord,hInactive⟩ :=
    D.exists_scoreRectangularChart hj f G (D.smooth_score i j) G.contDiff.contDiffOn hIndep
  refine ⟨e,b,hb,hxE,h0,hBox,?_,hInactive⟩
  intro z hz
  have hc := congrArg Prod.fst (hCoord z hz)
  change (e z).1 = D.score i (S.inverse j (a z)) - D.score i (S.inverse j (a x)) at hc
  rw [hrep z (hSource hz),hrep x hj,hi,sub_zero] at hc
  exact hc.symm

/-- The incident actual final material faces of a smooth original edge
are indexed by the two signed score sides. At the outer ball boundary
only the negative side is present. At a smooth divider inside the
ball both sides are present and have different face labels. -/
public theorem exists_originalEdge_faceIncidence_equiv (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily U) {x : M} (hx : x ∈ closure U)
    (i : Option (Fin D.n)) (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0) :
    ∃ label : {f : ConnectedComponents ↥U // x ∈ closure (F.finalFace f)} ≃
        {s : Bool // i = none → s = false},
      ∀ f, D.faceScoreSide (F.representative f.val).val i = if (label f).val then 1 else -1 := by
  classical
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hBall : IsOpen (S.position ⁻¹' Metric.ball y r) :=
    Metric.isOpen_ball.preimage S.proper.continuous
  have hU := hBall.sdiff D.isClosed_graph
  have hClosure (f : ConnectedComponents ↥U) : closure (F.finalFace f) = closure (C F f) :=
    F.closure_finalFace f hU.connectedComponentIn
  have hSubBall : U ⊆ D.score none ⁻¹' Iic (0 : ℝ) :=
    fun z hz ↦ ((D.mem_openBall_iff_boundary_score_neg hr z).mp hz.1).le
  have hNle : D.score none x ≤ 0 :=
    closure_minimal hSubBall (isClosed_Iic.preimage (D.continuous_score none)) hx
  let Faces := {f : ConnectedComponents ↥U // x ∈ closure (F.finalFace f)}
  let Signs := {s : Bool // i = none → s = false}
  let sign (f : Faces) : Signs := ⟨decide (0 < D.score i (F.representative f.val).val),fun hiN ↦ by
    subst i
    have hNeg := (D.mem_openBall_iff_boundary_score_neg hr _).mp (F.representative f.val).property.1
    exact decide_eq_false (not_lt_of_gt hNeg)⟩
  have hSign (f : Faces) : D.faceScoreSide (F.representative f.val).val i = if (sign f).val then 1 else -1 := by
    simp [sign,faceScoreSide]
  have hInj : Injective sign := by
    intro f g he
    have hsEq : D.faceScoreSide (F.representative f.val).val i =
        D.faceScoreSide (F.representative g.val).val i :=
      (hSign f).trans (he.symm ▸ (hSign g).symm)
    obtain ⟨j,hj⟩ := S.cover x
    obtain ⟨W,hW,hxW,hWS,hRead⟩ :=
      D.exists_local_face_iff_one_active_score hr (F.representative g.val).property
        ((hClosure g.val) ▸ g.property) j hj i hi hOnly
    obtain ⟨z,hzW,hzf⟩ := mem_closure_iff.mp ((hClosure f.val) ▸ f.property) W hW hxW
    have hPos := D.faceScoreSide_mul_pos hzf i
    rw [hsEq] at hPos
    have hzg := (hRead z hzW).mpr hPos
    have hLabel {g : ConnectedComponents ↥U} {z : M} (hz : z ∈ C F g) :
        ConnectedComponents.mk (⟨z,connectedComponentIn_subset _ _ hz⟩ : ↥U) = g := by
      change z ∈ connectedComponentIn U (F.representative g).val at hz
      rw [connectedComponentIn_eq_image (F.representative g).property] at hz
      obtain ⟨q,hq,rfl⟩ := hz
      exact (ConnectedComponents.coe_eq_coe'.2 hq).trans (F.represents g)
    exact Subtype.ext ((hLabel hzf).symm.trans (hLabel hzg))
  have hSurj : Surjective sign := by
    intro s
    obtain ⟨e,b,hb,hxE,hx0,hE,hCoord,hInactive⟩ := D.exists_regular_score_material_chart i hi
    let Hp := if s.val then Ioo (0 : ℝ) b else Ioo (-b) 0
    let R := Hp ×ˢ Ioo (-b) b
    have hP : Hp ⊆ Ioo (-b) b := by
      cases hs : s.val
      · intro t ht
        have h : t ∈ Ioo (-b) 0 := by simpa [Hp,hs] using ht
        exact ⟨h.1,h.2.trans hb⟩
      · intro t ht
        have h : t ∈ Ioo 0 b := by simpa [Hp,hs] using ht
        exact ⟨(neg_neg_of_pos hb).trans h.1,h.2⟩
    have hR : R ⊆ e.target := hE.symm ▸ Set.prod_mono hP Subset.rfl
    have hRconn : IsConnected R := by
      refine IsConnected.prod ?_ (isConnected_Ioo (neg_lt_self hb))
      cases hs : s.val
      · simpa [Hp,hs] using (isConnected_Ioo (neg_neg_of_pos hb))
      · simpa [Hp,hs] using (isConnected_Ioo hb)
    have hR0 : (0 : Plane) ∈ closure R := by
      rw [show R = Hp ×ˢ Ioo (-b) b from rfl,closure_prod_eq]
      refine ⟨?_,subset_closure ⟨neg_neg_of_pos hb,hb⟩⟩
      cases hs : s.val
      · rw [show Hp = Ioo (-b) 0 by simp [Hp,hs],closure_Ioo (neg_neg_of_pos hb).ne]
        exact ⟨neg_nonpos.mpr hb.le,le_rfl⟩
      · rw [show Hp = Ioo 0 b by simp [Hp,hs],closure_Ioo hb.ne]
        exact ⟨le_rfl,hb.le⟩
    have hRead (z : Plane) (hz : z ∈ R) : D.score i (e.symm z) = z.1 := by
      have h := hCoord (e.map_target (hR hz))
      change D.score i (e.symm z) = (e (e.symm z)).1 at h
      rwa [e.right_inv (hR hz)] at h
    have hSignRead (z : Plane) (hz : z ∈ R) :
        decide (0 < D.score i (e.symm z)) = s.val := by
      rw [hRead z hz]
      have hZ := hz.1
      cases hs : s.val
      · rw [show Hp = Ioo (-b) 0 by simp [Hp,hs]] at hZ
        exact decide_eq_false (not_lt_of_gt hZ.2)
      · rw [show Hp = Ioo 0 b by simp [Hp,hs]] at hZ
        exact decide_eq_true hZ.1
    have hSubset : e.symm '' R ⊆ U := by
      rintro v ⟨z,hz,rfl⟩
      have hzE := e.map_target (hR hz)
      refine (D.mem_materialFaceRegion_iff hr _).mpr ⟨?_,?_⟩
      · by_cases hn : i = none
        · have hZ := hz.1
          have hs := s.property hn
          have hup : Hp = Ioo (-b) 0 := by simp [Hp,hs]
          rw [hup] at hZ
          rw [← hn,hRead z hz]
          exact hZ.2
        · have hxNeg := lt_of_le_of_ne hNle (hOnly none (Ne.symm hn))
          have hWall := hInactive none hxNeg.ne _ hzE
          simpa [faceScoreSide,not_lt_of_gt hxNeg] using hWall
      · intro k
        by_cases hk : k = i
        · subst k
          rw [hRead z hz]
          have hZ := hz.1
          cases hs : s.val
          · rw [show Hp = Ioo (-b) 0 by simp [Hp,hs]] at hZ
            exact hZ.2.ne
          · rw [show Hp = Ioo 0 b by simp [Hp,hs]] at hZ
            exact hZ.1.ne'
        · exact fun h ↦ (ne_of_gt (hInactive k (hOnly k hk) _ hzE)) (mul_eq_zero_of_right _ h)
    have hP0 : e.symm 0 = x := by rw [← hx0,e.left_inv hxE]
    have h0 : (0 : Plane) ∈ e.target := hx0 ▸ e.map_source hxE
    have hC0 : x ∈ closure (e.symm '' R) :=
      hP0 ▸ mem_closure_image (e.symm.continuousAt h0) hR0
    obtain ⟨z,hz⟩ := hRconn.nonempty
    let v : ↥U := ⟨e.symm z,hSubset (mem_image_of_mem _ hz)⟩
    let f := ConnectedComponents.mk v
    have hpF : e.symm z ∈ C F f := by
      have hMem : F.representative f ∈ connectedComponent v :=
        ConnectedComponents.coe_eq_coe'.mp (F.represents f)
      have hv : v ∈ connectedComponent (F.representative f) :=
        (connectedComponent_eq hMem) ▸ (mem_connectedComponent (x := v))
      change e.symm z ∈ connectedComponentIn U (F.representative f).val
      rw [connectedComponentIn_eq_image (F.representative f).property]
      exact ⟨v,hv,rfl⟩
    have hPart : e.symm '' R ⊆ C F f := by
      have hConn := hRconn.image e.symm (e.continuousOn_symm.mono hR)
      change e.symm '' R ⊆ connectedComponentIn U (F.representative f).val
      rw [connectedComponentIn_eq hpF]
      exact hConn.isPreconnected.subset_connectedComponentIn (mem_image_of_mem _ hz) hSubset
    have hInc : x ∈ closure (F.finalFace f) :=
      (hClosure f).symm ▸ closure_mono hPart hC0
    refine ⟨⟨f,hInc⟩,Subtype.ext ?_⟩
    have hPos := D.faceScoreSide_mul_pos hpF i
    have hSign' := hSign ⟨f,hInc⟩
    rw [hSign'] at hPos
    have hVal := hSignRead z hz
    cases hCase : (sign ⟨f,hInc⟩).val <;> cases hs : s.val
    · rfl
    · simp [hCase] at hPos
      rw [hs] at hVal
      have hP : 0 < D.score i (e.symm z) := of_decide_eq_true hVal
      exact (hP.not_gt hPos).elim
    · simp [hCase] at hPos
      rw [hs] at hVal
      have hN : ¬ 0 < D.score i (e.symm z) := of_decide_eq_false hVal
      exact (hN hPos).elim
    · rfl
  exact ⟨Equiv.ofBijective sign ⟨hInj,hSurj⟩,hSign⟩


private theorem zero_mem_closure_signed_score_half (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) (i : Option (Fin D.n)) {b : ℝ} (hb : 0 < b) :
    0 ∈ closure (scoreSectorHalf b (D.faceScoreSide (F.representative f).val i)) := by
  rcases D.faceScoreSide_eq (F.representative f).val i with h | h
  · rw [h]
    have heq : scoreSectorHalf b 1 = Ioo 0 b := by
      ext t
      change (-b < t ∧ t < b) ∧ 0 < 1*t ↔ 0 < t ∧ t < b
      simp only [one_mul]
      exact ⟨fun ht ↦ ⟨ht.2,ht.1.2⟩,fun ht ↦ ⟨⟨(neg_neg_of_pos hb).trans ht.1,ht.2⟩,ht.1⟩⟩
    rw [heq,closure_Ioo hb.ne]
    exact ⟨le_rfl,hb.le⟩
  · rw [h]
    have heq : scoreSectorHalf b (-1) = Ioo (-b) 0 := by
      ext t
      change (-b < t ∧ t < b) ∧ 0 < (-1)*t ↔ -b < t ∧ t < 0
      simp only [neg_mul,one_mul,neg_pos]
      exact ⟨fun ht ↦ ⟨ht.1.1,ht.2⟩,fun ht ↦ ⟨⟨ht.1,ht.2.trans hb⟩,ht.2⟩⟩
    rw [heq,closure_Ioo (neg_neg_of_pos hb).ne]
    exact ⟨neg_nonpos.mpr hb.le,le_rfl⟩

/-- An actual material face incident at one point of a connected
regular original arc is incident along the entire arc. Thus a fixed
face and its signed score can label a complete original edge side
without a separate incidence choice at every parameter. -/
public theorem originalFace_incidence_along_regular_path (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {path : T → M} (hc : Continuous path)
    (i : Option (Fin D.n)) (hActive : ∀ t, D.score i (path t) = 0)
    (hOnly : ∀ t k, k ≠ i → D.score k (path t) ≠ 0)
    (t₀ : T) (h₀ : path t₀ ∈ closure (C F f)) :
    ∀ t, path t ∈ closure (C F f) := by
  let R := path ⁻¹' closure (C F f)
  have hRclosed : IsClosed R := isClosed_closure.preimage hc
  have hRopen : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨e,b,hb,htE,_,hBox,hScore,_,hLocal⟩ :=
      D.exists_one_active_score_sector hr (F.representative f).property ht i (hActive t) (hOnly t)
    refine mem_of_superset ((e.open_source.preimage hc).mem_nhds htE) fun v hv ↦ ?_
    have hvE : path v ∈ e.source := hv
    have hvT : e (path v) ∈ e.target := e.map_source hvE
    have hvBox : e (path v) ∈ Ioo (-b) b ×ˢ Ioo (-b) b := hBox ▸ hvT
    have hZero : (e (path v)).1 = 0 := (hScore hvE).symm.trans (hActive v)
    have hPlane : e (path v) ∈ closure
        (scoreSectorHalf b (D.faceScoreSide (F.representative f).val i) ×ˢ Ioo (-b) b) := by
      rw [closure_prod_eq]
      exact ⟨hZero.symm ▸ D.zero_mem_closure_signed_score_half F f i hb,subset_closure hvBox.2⟩
    have hPhysical := mem_closure_image (e.symm.continuousAt hvT) hPlane
    rw [e.left_inv hvE,← hLocal] at hPhysical
    exact closure_mono inter_subset_left hPhysical
  have hAll : R = univ := IsClopen.eq_univ ⟨hRclosed,hRopen⟩ ⟨t₀,h₀⟩
  intro t
  change t ∈ R
  rw [hAll]
  exact mem_univ _

/-- The intrinsic section can be constructed from a single known
incidence of the chosen material face with the interior of the actual
refined original subedge. Regularity along the arc propagates it. -/
public theorem exists_originalEdge_germLift_of_one_incident_point (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing (F.chart f '' C F f) (F.cuts f))
    {ι : Type*} {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {p : ∀ i, Fin (n i+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
    (k : ι) (d : Fin (n (Sum.inl k))) (i : Option (Fin D.n)) :
    let path := periodicGraphEdgePath (Sum.elim α F.path) p ⟨Sum.inl k,d⟩
    (∃ t : I°, path t.val ∈ closure (C F f)) →
    (∀ t : I°, D.score i (path t.val) = 0) →
    (∀ t : I°, ∀ l, l ≠ i → D.score l (path t.val) ≠ 0) →
    ∃ γ : I° → MaterialCutOpen (F.finalFace f), Continuous γ ∧
      (∀ t, (γ t).project.val = path t.val) ∧
      (∀ (t : I°) (z : MaterialCutOpen (F.finalFace f)),
        z.project.val = path t.val → z = γ t) ∧
      ∀ t, (γ t).project.val ∈ frontier (F.finalFace f) ∧
        (γ t).side.IsOn {z | 0 < D.faceScoreSide (F.representative f).val i * D.score i z} := by
  intro path hIncident hActive hOnly
  obtain ⟨t,ht⟩ := hIncident
  let : ConnectedSpace ↥I° := Subtype.connectedSpace (isConnected_Ioo (show (0 : ℝ) < 1 from zero_lt_one))
  have hPath : Continuous (fun t : I° ↦ path t.val) := by
    let u (t : I°) : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩
    have hu : Continuous u := continuous_subtype_val.subtype_mk _
    exact (data.embed ⟨Sum.inl k,d⟩).continuous.comp hu
  have hAll := D.originalFace_incidence_along_regular_path hr F f hPath i hActive hOnly t ht
  exact D.exists_originalEdge_germLift hr hC2 F f j hChart hMin data k d i hAll hActive hOnly

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
