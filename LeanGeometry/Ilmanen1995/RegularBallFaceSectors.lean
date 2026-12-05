module

public import LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
import all LeanGeometry.Ilmanen1995.MaterialArrangementComponents
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-! # Local sectors of the actual material face of a regular ball -/

namespace LeanGeometry.Ilmanen1995
namespace RegularBallCoordinateArrangement

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

omit [T2Space M] in
/-- The boundary score is negative precisely in the actual material
preimage of the open ball. -/
public theorem mem_openBall_iff_boundary_score_neg (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) (z : M) :
    z ∈ S.position ⁻¹' Metric.ball y r ↔ D.score none z < 0 := by
  change dist (S.position z) y < r ↔ _
  rw [dist_eq_norm,D.boundary_score,sub_neg,sq_lt_sq₀ (norm_nonneg _) hr]

omit [T2Space M] in
/-- The actual face region consists of the open-ball points off all
physical score levels. -/
public theorem mem_materialFaceRegion_iff (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) (z : M) :
    z ∈ S.position ⁻¹' Metric.ball y r \ D.graph ↔
      D.score none z < 0 ∧ ∀ i, D.score i z ≠ 0 := by
  rw [Set.mem_sdiff,D.mem_openBall_iff_boundary_score_neg hr]
  simp only [graph,mem_iUnion,mem_ofPred_eq,not_exists]

omit [T2Space M] in
/-- A face lies off the zero level of every score. -/
public theorem score_ne_zero_of_mem_face (D : RegularBallCoordinateArrangement S y r)
    {seed z : M} (hz : z ∈ connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed)
    (i : Option (Fin D.n)) : D.score i z ≠ 0 := by
  intro hi
  exact (connectedComponentIn_subset _ _ hz).2 (mem_iUnion.mpr ⟨i,hi⟩)

omit [T2Space M] in
/-- Choose a real multiplier so the score is positive on the side
containing the chosen seed. -/
@[expose] public noncomputable def faceScoreSide (D : RegularBallCoordinateArrangement S y r)
    (seed : M) (i : Option (Fin D.n)) : ℝ :=
  if 0 < D.score i seed then 1 else -1

omit [T2Space M] in
public theorem faceScoreSide_eq (D : RegularBallCoordinateArrangement S y r)
    (seed : M) (i : Option (Fin D.n)) :
    D.faceScoreSide seed i = 1 ∨ D.faceScoreSide seed i = -1 := by
  unfold faceScoreSide
  split_ifs <;> simp

omit [T2Space M] in
/-- The sign multiplier determined by the seed works on the entire
actual connected component. -/
public theorem faceScoreSide_mul_pos (D : RegularBallCoordinateArrangement S y r)
    {seed z : M} (hz : z ∈ connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed)
    (i : Option (Fin D.n)) : 0 < D.faceScoreSide seed i * D.score i z := by
  let A := S.position ⁻¹' Metric.ball y r \ D.graph
  let F := connectedComponentIn A seed
  have hseed : seed ∈ F := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩)
  have h0 : ∀ w ∈ F, D.score i w ≠ 0 := fun _ hw ↦ D.score_ne_zero_of_mem_face hw i
  have hC : IsPreconnected F := isPreconnected_connectedComponentIn
  have hCont : ContinuousOn (D.score i) F := (D.continuous_score i).continuousOn
  by_cases hs : 0 < D.score i seed
  · have hPos : 0 < D.score i z := by
      by_contra! hNeg
      obtain ⟨w,hw,hw0⟩ := hC.intermediate_value hz hseed hCont
        (show (0 : ℝ) ∈ Icc (D.score i z) (D.score i seed) from ⟨hNeg,hs.le⟩)
      exact h0 w hw hw0
    simpa [faceScoreSide,hs] using hPos
  · have hNeg : D.score i z < 0 := by
      by_contra! hPos
      obtain ⟨w,hw,hw0⟩ := hC.intermediate_value hseed hz hCont
        (show (0 : ℝ) ∈ Icc (D.score i seed) (D.score i z) from ⟨le_of_not_gt hs,hPos⟩)
      exact h0 w hw hw0
    simpa [faceScoreSide,hs] using hNeg

omit [T2Space M] in
/-- The inward multiplier for the original ball is always minus one. -/
public theorem faceScoreSide_boundary (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) {seed : M} (hseed : seed ∈ S.position ⁻¹' Metric.ball y r) :
    D.faceScoreSide seed none = -1 := by
  have hn := (D.mem_openBall_iff_boundary_score_neg hr seed).mp hseed
  simp [faceScoreSide,not_lt_of_gt hn]

omit [T2Space M] in
/-- Along an actual open crosscut the sign is the sign of its original
face and none of the score levels is crossed. -/
public theorem faceScoreSide_mul_pos_on_slit (D : RegularBallCoordinateArrangement S y r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (d : F.Cut) (i : Option (Fin D.n)) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < D.faceScoreSide (F.representative d.1).val i * D.score i (F.path d t) :=
  D.faceScoreSide_mul_pos (F.open_path_subset_face d (mem_image_of_mem _ ht)) i

/-- The half interval selected by the actual sign of a score. -/
@[expose] public def scoreSectorHalf (b ε : ℝ) : Set ℝ :=
  Ioo (-b) b ∩ {t | 0 < ε*t}

private theorem convex_scoreSectorHalf (b ε : ℝ) : Convex ℝ (scoreSectorHalf b ε) := by
  refine (convex_Ioo _ _).inter ?_
  convert (convex_Ioi (0 : ℝ)).linear_preimage (ε • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) using 1
  ext t
  simp [smul_eq_mul]

omit [T2Space M] in
private theorem exists_scoreRectangularChart (D : RegularBallCoordinateArrangement S y r)
    {j : ℕ} {p : M} (hp : p ∈ (S.charts j).source) (f g : Plane → ℝ)
    (hf : ContDiffOn ℝ 1 f (S.charts j).target) (hg : ContDiffOn ℝ 1 g (S.charts j).target)
    (hIndep : LinearIndependent ℝ ![fderiv ℝ f (S.charts j p), fderiv ℝ g (S.charts j p)]) :
    ∃ (e : OpenPartialHomeomorph M Plane) (b : ℝ), 0 < b ∧ p ∈ e.source ∧
      e.target = Ioo (-b) b ×ˢ Ioo (-b) b ∧ e p = 0 ∧
      e.source ⊆ (S.charts j).source ∧
      (∀ z ∈ e.source, e z = (f (S.charts j z) - f (S.charts j p),
        g (S.charts j z) - g (S.charts j p))) ∧
      ∀ k, D.score k p ≠ 0 → ∀ z ∈ e.source, 0 < D.faceScoreSide p k * D.score k z := by
  let a := S.charts j
  let W := ⋂ k : {k // D.score k p ≠ 0}, {z : M | 0 < D.faceScoreSide p k.val * D.score k.val z}
  have hW : IsOpen W := isOpen_iInter_of_finite fun k ↦
    isOpen_Ioi.preimage (continuous_const.mul (D.continuous_score k.val))
  have hpW : p ∈ W := by
    apply mem_iInter.mpr
    intro k
    change 0 < D.faceScoreSide p k.val * D.score k.val p
    rcases lt_or_gt_of_ne k.property with hn | hpos
    · simpa [faceScoreSide,not_lt_of_gt hn] using hn
    · simp [faceScoreSide,hpos]
  let V := a.target ∩ a.symm ⁻¹' W
  have hV : IsOpen V := a.continuousOn_symm.isOpen_inter_preimage a.open_target hW
  have hpV : a p ∈ V := ⟨a.map_source hp,by rw [mem_preimage,a.left_inv hp]; exact hpW⟩
  have hDim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  obtain ⟨d,b,hb,hpd,hdV,hBox,h0,hCoord,_,_⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials hDim (by simp) hV hpV
      (hf.mono inter_subset_left) (hg.mono inter_subset_left) hIndep
  let e := a.trans d
  have hdt : d.source ⊆ a.target := hdV.trans inter_subset_left
  have hTransTarget : d.target ⊆ d.symm ⁻¹' a.target :=
    fun _ hz ↦ hdt (d.map_target hz)
  have heBox : e.target = Ioo (-b) b ×ˢ Ioo (-b) b := by
    rw [OpenPartialHomeomorph.trans_target,inter_eq_left.mpr hTransTarget,hBox]
  refine ⟨e,b,hb,⟨hp,hpd⟩,heBox,h0,inter_subset_left,fun z hz ↦ hCoord hz.2,?_⟩
  intro k hk z hz
  have hzW : z ∈ W := by
    have h : a.symm (a z) ∈ W := (hdV hz.2).2
    rwa [a.left_inv hz.1] at h
  exact mem_iInter.mp hzW ⟨k,hk⟩

omit [T2Space M] in
private theorem local_face_eq_scoreSector (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) {seed p : M}
    (hseed : seed ∈ S.position ⁻¹' Metric.ball y r \ D.graph)
    (hp : p ∈ closure (connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed))
    (e : OpenPartialHomeomorph M Plane) (hpE : p ∈ e.source)
    (I : Set (Option (Fin D.n))) (hI : ∀ k ∉ I, D.score k p ≠ 0)
    (hInactive : ∀ k, D.score k p ≠ 0 → ∀ z ∈ e.source, 0 < D.faceScoreSide p k * D.score k z)
    (Q : Set Plane) (hQE : Q ⊆ e.target) (hPre : IsPreconnected Q)
    (hQ : ∀ z ∈ e.source, e z ∈ Q ↔ ∀ k ∈ I, 0 < D.faceScoreSide seed k * D.score k z) :
    connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed ∩ e.source =
      e.symm '' Q := by
  let A := S.position ⁻¹' Metric.ball y r \ D.graph
  let F := connectedComponentIn A seed
  let B := e.symm '' Q
  have hFsub : F ∩ e.source ⊆ B := by
    rintro z ⟨hzF,hzE⟩
    exact ⟨e z,(hQ z hzE).mpr (fun k _ ↦ D.faceScoreSide_mul_pos hzF k),e.left_inv hzE⟩
  obtain ⟨w,hwE,hwF⟩ := mem_closure_iff.mp hp e.source e.open_source hpE
  have hWB := hFsub ⟨hwF,hwE⟩
  have hAgree (k : Option (Fin D.n)) (hk : k ∉ I) :
      D.faceScoreSide seed k = D.faceScoreSide p k := by
    have hs := D.faceScoreSide_mul_pos hwF k
    have hp' := hInactive k (hI k hk) w hwE
    rcases D.faceScoreSide_eq seed k with h₁ | h₁ <;>
      rcases D.faceScoreSide_eq p k with h₂ | h₂ <;> simp [h₁,h₂] at hs hp' ⊢ <;> linarith
  have hBA : B ⊆ A := by
    rintro _ ⟨z,hz,rfl⟩
    have hzE := e.map_target (hQE hz)
    have hPos (k : Option (Fin D.n)) :
        0 < D.faceScoreSide seed k * D.score k (e.symm z) := by
      by_cases hk : k ∈ I
      · exact (hQ _ hzE).mp (by rwa [e.right_inv (hQE hz)]) k hk
      · rw [hAgree k hk]
        exact hInactive k (hI k hk) _ hzE
    refine (D.mem_materialFaceRegion_iff hr _).mpr ⟨?_,?_⟩
    · have hN := hPos none
      rw [D.faceScoreSide_boundary hr hseed.1] at hN
      linarith
    · intro k hk
      have hn := hPos k
      rw [hk,mul_zero] at hn
      exact (lt_irrefl 0) hn
  have hBPre : IsPreconnected B := hPre.image _ (e.continuousOn_symm.mono hQE)
  have hBF := hBPre.subset_connectedComponentIn hWB hBA
  rw [← connectedComponentIn_eq hwF] at hBF
  exact hFsub.antisymm fun z hz ↦ ⟨hBF hz,by
    obtain ⟨v,hv,rfl⟩ := hz
    exact e.map_target (hQE hv)⟩

omit [T2Space M] in
/-- With one actual active score, the chosen face occupies exactly one
open half of a centered rectangle. All other scores keep their signs. -/
public theorem exists_one_active_score_sector (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) {seed p : M} (hseed : seed ∈ S.position ⁻¹' Metric.ball y r \ D.graph)
    (hp : p ∈ closure (connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed))
    (i : Option (Fin D.n)) (hi : D.score i p = 0)
    (hOnly : ∀ k, k ≠ i → D.score k p ≠ 0) :
    ∃ (e : OpenPartialHomeomorph M Plane) (b : ℝ), 0 < b ∧ p ∈ e.source ∧ e p = 0 ∧
      e.target = Ioo (-b) b ×ˢ Ioo (-b) b ∧
      EqOn (D.score i) (Prod.fst ∘ e) e.source ∧
      (∀ k, k ≠ i → ∀ z ∈ e.source, 0 < D.faceScoreSide p k * D.score k z) ∧
      connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed ∩ e.source =
        e.symm '' (scoreSectorHalf b (D.faceScoreSide seed i) ×ˢ Ioo (-b) b) := by
  obtain ⟨j,hj⟩ := S.cover p
  let a := S.charts j
  have hrep (z : M) (hz : z ∈ a.source) : S.inverse j (a z) = z :=
    (S.inverse_eq j (a.map_source hz)).trans (a.left_inv hz)
  obtain ⟨G,hG⟩ := exists_linear_transverse_to_covector (D.regular j p hj i hi)
  let f := D.score i ∘ S.inverse j
  have hIndep : LinearIndependent ℝ ![fderiv ℝ f (a p), fderiv ℝ G (a p)] := by
    rw [G.hasFDerivAt.fderiv]
    exact hG
  obtain ⟨e,b,hb,hpE,hBox,h0,hSource,hCoord,hInactive⟩ :=
    D.exists_scoreRectangularChart hj f G (D.smooth_score i j) G.contDiff.contDiffOn hIndep
  have hFirst : EqOn (D.score i) (Prod.fst ∘ e) e.source := by
    intro z hz
    have hc := congrArg Prod.fst (hCoord z hz)
    change (e z).1 = D.score i (S.inverse j (a z)) - D.score i (S.inverse j (a p)) at hc
    rw [hrep z (hSource hz),hrep p hj,hi,sub_zero] at hc
    exact hc.symm
  let Q := scoreSectorHalf b (D.faceScoreSide seed i) ×ˢ Ioo (-b) b
  have hQSet : Q ⊆ e.target := by rw [hBox]; exact fun _ hz ↦ ⟨hz.1.1,hz.2⟩
  have hQPre : IsPreconnected Q :=
    (convex_scoreSectorHalf _ _).isPreconnected.prod (convex_Ioo _ _).isPreconnected
  refine ⟨e,b,hb,hpE,h0,hBox,hFirst,fun k hk ↦ hInactive k (hOnly k hk),?_⟩
  apply D.local_face_eq_scoreSector hr hseed hp e hpE {i}
    (fun k hk ↦ hOnly k hk) hInactive Q hQSet hQPre
  intro z hz
  have hT : e z ∈ Ioo (-b) b ×ˢ Ioo (-b) b := hBox ▸ e.map_source hz
  change ((e z).1 ∈ Ioo (-b) b ∧ 0 < D.faceScoreSide seed i * (e z).1) ∧
    (e z).2 ∈ Ioo (-b) b ↔ _
  have hF : D.score i z = (e z).1 := hFirst hz
  rw [← hF]
  have hI : D.score i z ∈ Ioo (-b) b := hF.symm ▸ hT.1
  simp [hI,hT.2]

omit [T2Space M] in
/-- At a crossing of two actual active scores, the chosen face
occupies exactly the quadrant selected by its two signs. -/
public theorem exists_two_active_score_sector (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) {seed p : M} (hseed : seed ∈ S.position ⁻¹' Metric.ball y r \ D.graph)
    (hp : p ∈ closure (connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed))
    (i k : Option (Fin D.n)) (hik : i ≠ k) (hi : D.score i p = 0) (hk : D.score k p = 0) :
    ∃ (e : OpenPartialHomeomorph M Plane) (b : ℝ), 0 < b ∧ p ∈ e.source ∧ e p = 0 ∧
      e.target = Ioo (-b) b ×ˢ Ioo (-b) b ∧
      EqOn (D.score i) (Prod.fst ∘ e) e.source ∧ EqOn (D.score k) (Prod.snd ∘ e) e.source ∧
      (∀ l, l ≠ i → l ≠ k → ∀ z ∈ e.source, 0 < D.faceScoreSide p l * D.score l z) ∧
      connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed ∩ e.source =
        e.symm '' (scoreSectorHalf b (D.faceScoreSide seed i) ×ˢ
          scoreSectorHalf b (D.faceScoreSide seed k)) := by
  obtain ⟨j,hj⟩ := S.cover p
  have hRep (z : M) (hz : z ∈ (S.charts j).source) : S.inverse j (S.charts j z) = z :=
    (S.inverse_eq j ((S.charts j).map_source hz)).trans ((S.charts j).left_inv hz)
  obtain ⟨e,b,hb,hpE,hBox,h0,hSource,hCoord,hInactive⟩ :=
    D.exists_scoreRectangularChart hj (D.score i ∘ S.inverse j) (D.score k ∘ S.inverse j)
      (D.smooth_score i j) (D.smooth_score k j) (D.crossing j p hj i k hik hi hk)
  have hCoords (z : M) (hz : z ∈ e.source) : e z = (D.score i z,D.score k z) := by
    have hs := hCoord z hz
    simp only [comp_apply,hRep z (hSource hz),hRep p hj,hi,hk,sub_zero] at hs
    exact hs
  have hFirst : EqOn (D.score i) (Prod.fst ∘ e) e.source :=
    fun z hz ↦ (congrArg Prod.fst (hCoords z hz)).symm
  have hSecond : EqOn (D.score k) (Prod.snd ∘ e) e.source :=
    fun z hz ↦ (congrArg Prod.snd (hCoords z hz)).symm
  let Q := scoreSectorHalf b (D.faceScoreSide seed i) ×ˢ scoreSectorHalf b (D.faceScoreSide seed k)
  have hQSet : Q ⊆ e.target := by rw [hBox]; exact fun _ hz ↦ ⟨hz.1.1,hz.2.1⟩
  have hQPre : IsPreconnected Q :=
    (convex_scoreSectorHalf _ _).isPreconnected.prod (convex_scoreSectorHalf _ _).isPreconnected
  have hOther (l : Option (Fin D.n)) (hli : l ≠ i) (hlk : l ≠ k) : D.score l p ≠ 0 :=
    D.no_triple p i k l hik hli.symm hlk.symm hi hk
  refine ⟨e,b,hb,hpE,h0,hBox,hFirst,hSecond,fun l hli hlk ↦ hInactive l (hOther l hli hlk),?_⟩
  apply D.local_face_eq_scoreSector hr hseed hp e hpE {i,k}
    (fun l hl ↦ hOther l (fun h ↦ hl (Or.inl h)) (fun h ↦ hl (Or.inr h))) hInactive Q hQSet hQPre
  intro z hz
  have hT : e z ∈ Ioo (-b) b ×ˢ Ioo (-b) b := hBox ▸ e.map_source hz
  change ((e z).1 ∈ Ioo (-b) b ∧ 0 < D.faceScoreSide seed i * (e z).1) ∧
    ((e z).2 ∈ Ioo (-b) b ∧ 0 < D.faceScoreSide seed k * (e z).2) ↔ _
  have h1 : D.score i z = (e z).1 := hFirst hz
  have h2 : D.score k z = (e z).2 := hSecond hz
  rw [← h1,← h2]
  have hI : D.score i z ∈ Ioo (-b) b := h1.symm ▸ hT.1
  have hK : D.score k z ∈ Ioo (-b) b := h2.symm ▸ hT.2
  simp [hI,hK]

omit [T2Space M] in
/-- In any original chart containing a point with one active score, an
open neighborhood reads membership of the actual face by that one side. -/
public theorem exists_local_face_iff_one_active_score (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) {seed p : M} (hseed : seed ∈ S.position ⁻¹' Metric.ball y r \ D.graph)
    (hp : p ∈ closure (connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed))
    (j : ℕ) (hpj : p ∈ (S.charts j).source)
    (i : Option (Fin D.n)) (hi : D.score i p = 0)
    (hOnly : ∀ k, k ≠ i → D.score k p ≠ 0) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ (S.charts j).source ∧
      ∀ z ∈ W, z ∈ connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed ↔
        0 < D.faceScoreSide seed i * D.score i z := by
  obtain ⟨e,b,_,hpE,_,hBox,hFirst,_,hFace⟩ :=
    D.exists_one_active_score_sector hr hseed hp i hi hOnly
  refine ⟨e.source ∩ (S.charts j).source,e.open_source.inter (S.charts j).open_source,
    ⟨hpE,hpj⟩,inter_subset_right,?_⟩
  intro z hz
  refine ⟨fun hzF ↦ D.faceScoreSide_mul_pos hzF i,?_⟩
  intro hPos
  have hB : e z ∈ Ioo (-b) b ×ˢ Ioo (-b) b := hBox ▸ e.map_source hz.1
  have h1 : D.score i z = (e z).1 := hFirst hz.1
  have hzI : e z ∈ scoreSectorHalf b (D.faceScoreSide seed i) ×ˢ Ioo (-b) b :=
    ⟨⟨hB.1,h1 ▸ hPos⟩,hB.2⟩
  exact (hFace.symm ▸ (show z ∈ e.symm '' _ from ⟨e z,hzI,e.left_inv hz.1⟩)).1

omit [T2Space M] in
/-- At an actual crossing, both signed score inequalities are necessary
and sufficient for local membership of the chosen face. -/
public theorem exists_local_face_iff_two_active_scores (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) {seed p : M} (hseed : seed ∈ S.position ⁻¹' Metric.ball y r \ D.graph)
    (hp : p ∈ closure (connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed))
    (j : ℕ) (hpj : p ∈ (S.charts j).source)
    (i k : Option (Fin D.n)) (hik : i ≠ k) (hi : D.score i p = 0) (hk : D.score k p = 0) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ (S.charts j).source ∧
      ∀ z ∈ W, z ∈ connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed ↔
        0 < D.faceScoreSide seed i * D.score i z ∧ 0 < D.faceScoreSide seed k * D.score k z := by
  obtain ⟨e,b,_,hpE,_,hBox,hFirst,hSecond,_,hFace⟩ :=
    D.exists_two_active_score_sector hr hseed hp i k hik hi hk
  refine ⟨e.source ∩ (S.charts j).source,e.open_source.inter (S.charts j).open_source,
    ⟨hpE,hpj⟩,inter_subset_right,?_⟩
  intro z hz
  refine ⟨fun hzF ↦ ⟨D.faceScoreSide_mul_pos hzF i,D.faceScoreSide_mul_pos hzF k⟩,?_⟩
  rintro ⟨hPosI,hPosK⟩
  have hB : e z ∈ Ioo (-b) b ×ˢ Ioo (-b) b := hBox ▸ e.map_source hz.1
  have h1 : D.score i z = (e z).1 := hFirst hz.1
  have h2 : D.score k z = (e z).2 := hSecond hz.1
  have hzI : e z ∈ scoreSectorHalf b (D.faceScoreSide seed i) ×ˢ
      scoreSectorHalf b (D.faceScoreSide seed k) :=
    ⟨⟨hB.1,h1 ▸ hPosI⟩,⟨hB.2,h2 ▸ hPosK⟩⟩
  exact (hFace.symm ▸ (show z ∈ e.symm '' _ from ⟨e z,hzI,e.left_inv hz.1⟩)).1

omit [T2Space M] in
/-- Every actual frontier point has one active score or two distinct
active scores. In the second case the arrangement excludes any third. -/
public theorem active_scores_of_mem_face_frontier (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) {seed p : M}
    (hp : p ∈ frontier (connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) seed)) :
    (∃ i, D.score i p = 0 ∧ ∀ k, k ≠ i → D.score k p ≠ 0) ∨
      ∃ i k, i ≠ k ∧ D.score i p = 0 ∧ D.score k p = 0 ∧
        ∀ l, l ≠ i → l ≠ k → D.score l p ≠ 0 := by
  let B := S.position ⁻¹' Metric.ball y r
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hB : IsOpen B := Metric.isOpen_ball.preimage S.proper.continuous
  have hpG : p ∈ D.graph := by
    by_cases hIn : p ∈ B
    · exact frontier_connectedComponentIn_sdiff_inter_subset hB D.isClosed_graph seed ⟨hp,hIn⟩
    · have hC : p ∈ closure (B \ D.graph) :=
        closure_mono (connectedComponentIn_subset _ seed) (frontier_subset_closure hp)
      exact D.frontier_open_faces_subset_graph hr ⟨hC,fun h ↦ hIn (interior_subset h).1⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hpG
  by_cases hOther : ∃ k, k ≠ i ∧ D.score k p = 0
  · obtain ⟨k,hki,hk⟩ := hOther
    exact Or.inr ⟨i,k,hki.symm,hi,hk,
      fun l hli hlk ↦ D.no_triple p i k l hki.symm hli.symm hlk.symm hi hk⟩
  · exact Or.inl ⟨i,hi,fun k hki hk ↦ hOther ⟨k,hki,hk⟩⟩

omit [T2Space M] in
/-- At an actual slit endpoint on a score level, a nonzero derivative
along the slit oriented into the face has the sign selected by the
original face. The parameter is measured from the chosen endpoint. -/
public theorem faceScoreSide_mul_deriv_pos_of_hasDerivAt_slit_endpoint
    (D : RegularBallCoordinateArrangement S y r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (d : F.Cut) (i : Option (Fin D.n)) (right : Bool) {v : ℝ}
    (hZero : D.score i (F.path d (if right then 1 else 0)) = 0)
    (hDer : HasDerivAt (fun t : ℝ ↦ D.score i (F.path d (if right then 1-t else t))) v 0)
    (hv : v ≠ 0) :
    0 < D.faceScoreSide (F.representative d.1).val i * v := by
  let ε := D.faceScoreSide (F.representative d.1).val i
  let f (t : ℝ) := ε * D.score i (F.path d (if right then 1-t else t))
  have hf0 : f 0 = 0 := by
    simp only [f,sub_zero,hZero,mul_zero]
  have hfD : HasDerivAt f (ε*v) 0 := hDer.const_mul ε
  have hN : ε*v ≠ 0 := by
    rcases D.faceScoreSide_eq (F.representative d.1).val i with h | h <;>
      simpa [ε,h] using hv
  by_contra! hNonpos
  have hRight := (eventually_mem_rectangularChartHalf_of_hasDerivAt hfD hN
    (show (0 : ℝ) < 1 by norm_num)).1
  have hLo : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hHi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := hLo.and hHi
  obtain ⟨t,htH,ht⟩ := (hRight.and hIoo).exists
  have hArg : (if right then 1-t else t) ∈ Ioo 0 1 := by
    cases right
    · exact ht
    · exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hPos : 0 < f t := D.faceScoreSide_mul_pos_on_slit F d i hArg
  have hNot : ¬ 0 < ε*v := not_lt_of_ge hNonpos
  have hFt : f t ∈ Ioo (-1) 0 := by
    simpa [rectangularChartHalf,hNot,hf0] using htH
  exact (not_lt_of_ge hPos.le) hFt.2

end RegularBallCoordinateArrangement
end LeanGeometry.Ilmanen1995
