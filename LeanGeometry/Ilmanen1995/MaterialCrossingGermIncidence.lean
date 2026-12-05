module

public import LeanGeometry.Ilmanen1995.RegularBallCrossingBankBasis
public import LeanGeometry.Ilmanen1995.MaterialSideGermGraphCrossing
public import LeanGeometry.Ilmanen1995.MaterialCutOpenTopology
import all LeanGeometry.Ilmanen1995.RegularBallCrossingBankBasis
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphCrossing
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-! # Physical graph rays and the same material germ at a crossing -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement.FinalCrossingPatch

open Filter Function Metric Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {p : M} {i k : Option (Fin D.n)} {n : ℕ∞ω} (P : D.FinalCrossingPatch F p i k n)

local notation "e" => P.crossing.chart
local notation "R" => P.crossing.radius
local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

private theorem side_eq_decide_of_mul_pos {s : Bool} {u v : ℝ}
    (hv : if s then 0 < v else v < 0)
    (hPos : 0 < (if 0 < u then 1 else -1) * v) : s = decide (0 < u) := by
  cases s <;> by_cases hu : 0 < u <;> simp_all <;> linarith

/-- Both signs of a quadrant in the selected face are the globally
constant signs of the original active scores on that face. -/
public theorem crossingBankLabel_signs (f : ConnectedComponents ↥U)
    (a : P.CrossingBankLabel f) :
    a.val = (decide (0 < D.score i (F.representative f).val),
      decide (0 < D.score k (F.representative f).val)) := by
  obtain ⟨x,hx⟩ := (P.isOpen_isConnected_sector P.crossing.radius_pos le_rfl a.val.1 a.val.2).2.nonempty
  have hxF := a.property.2 hx
  have hxC : x ∈ connectedComponentIn U (F.representative f).val := hxF.1
  obtain ⟨z,hz,rfl⟩ := hx
  have hT := box_subset_target P (le_refl R)
    ⟨crossingOpenHalf_subset_box P.crossing.radius_pos _ hz.1,
      crossingOpenHalf_subset_box P.crossing.radius_pos _ hz.2⟩
  have hCoord := (P.crossing.coordinate_eq ((e).map_target hT))
  rw [(e).right_inv hT] at hCoord
  have h1 : z.1 = D.score i ((e).symm z) := congrArg Prod.fst hCoord
  have h2 : z.2 = D.score k ((e).symm z) := congrArg Prod.snd hCoord
  have hs₁ : if a.val.1 then 0 < z.1 else z.1 < 0 := by
    cases ha : a.val.1
    · exact (show z.1 ∈ crossingOpenHalf R false from ha ▸ hz.1).2
    · exact (show z.1 ∈ crossingOpenHalf R true from ha ▸ hz.1).1
  have hs₂ : if a.val.2 then 0 < z.2 else z.2 < 0 := by
    cases ha : a.val.2
    · exact (show z.2 ∈ crossingOpenHalf R false from ha ▸ hz.2).2
    · exact (show z.2 ∈ crossingOpenHalf R true from ha ▸ hz.2).1
  exact Prod.ext
    (side_eq_decide_of_mul_pos hs₁ (h1.symm ▸ D.faceScoreSide_mul_pos hxC i))
    (side_eq_decide_of_mul_pos hs₂ (h2.symm ▸ D.faceScoreSide_mul_pos hxC k))

/-- The selected original face can approach the crossing in at most
one quadrant, since the two signed scores are fixed on the face. -/
public theorem subsingleton_crossingBankLabel (f : ConnectedComponents ↥U) :
    Subsingleton (P.CrossingBankLabel f) :=
  ⟨fun a b ↦ Subtype.ext ((P.crossingBankLabel_signs f a).trans (P.crossingBankLabel_signs f b).symm)⟩

/-- A signed chart ray bounds the quadrant if its longitudinal sign
matches the corresponding quadrant coordinate. The first flag labels
the vertical axis. -/
@[expose] public def crossingRayBounds (a ray : Bool × Bool) : Prop :=
  ray = (false,a.1) ∨ ray = (true,a.2)

/-- At any positive distance inside the window, precisely the two
signed rays bounding the selected quadrant lie in its closed bank. -/
public theorem signedRay_mem_closure_crossingBank_iff [T2Space M]
    (f : ConnectedComponents ↥U) {b u : ℝ} (hb : 0 < b) (hbR : b < R)
    (a : P.CrossingBankLabel f) (ray : Bool × Bool) (hu : u ∈ Ioo 0 b) :
    (e).symm (crossingChartSignedAxisPoint ray u) ∈
      closure ((P.crossingBanks f b hb hbR.le).bank a) ↔ crossingRayBounds a.val ray := by
  rw [P.crossingBanks_bank]
  rcases ray with ⟨axis,sgn⟩
  have h : (if sgn then u else -u) ∈ crossingOpenHalf b sgn := by
    cases sgn
    · exact ⟨neg_lt_neg hu.2,neg_lt_zero.mpr hu.1⟩
    · exact hu
  obtain ⟨hHorizontal,hVertical⟩ := P.ray_mem_closure_sector_iff hb hbR a.val.1 a.val.2 sgn h
  cases axis
  · simpa [crossingRayBounds,crossingChartSignedAxisPoint,crossingChartAxisPoint] using hHorizontal
  · simpa [crossingRayBounds,crossingChartSignedAxisPoint,crossingChartAxisPoint] using hVertical

/-- On a physical ray inside the crossing chart the material point
is in the actual window, with no assumption that this ray bounds
the selected face. -/
public theorem signedRay_mem_crossingWindow
    (f : ConnectedComponents ↥U) {b u : ℝ} (hb : 0 < b) (hbR : b ≤ R)
    (ray : Bool × Bool) (hu : u ∈ Ioo 0 b) :
    (e).symm (crossingChartSignedAxisPoint ray u) ∈ (P.crossingBanks f b hb hbR).window := by
  rw [P.crossingBanks_window]
  have hu' : u ∈ Ioo (-b) b := ⟨(neg_neg_of_pos hb).trans hu.1,hu.2⟩
  have hneg : -u ∈ Ioo (-b) b := ⟨neg_lt_neg hu.2,(neg_lt_zero.mpr hu.1).trans hb⟩
  have h0 : (0 : ℝ) ∈ Ioo (-b) b := ⟨neg_neg_of_pos hb,hb⟩
  rcases ray with ⟨a,s⟩
  cases a <;> cases s <;> apply mem_image_of_mem _
  exacts [⟨hneg,h0⟩,⟨hu',h0⟩,⟨h0,hneg⟩,⟨h0,hu'⟩]

private theorem crossingBank_eq_window_inter_face
    (f : ConnectedComponents ↥U) {b : ℝ} (hb : 0 < b) (hbR : b ≤ R)
    (a : P.CrossingBankLabel f) :
    (P.crossingBanks f b hb hbR).bank a =
      (P.crossingBanks f b hb hbR).window ∩ F.finalFace f := by
  let B := P.crossingBanks f b hb hbR
  let _ := P.subsingleton_crossingBankLabel f
  rw [← B.union_bank]
  exact subset_antisymm (subset_iUnion B.bank a)
    (iUnion_subset fun c ↦ (Subsingleton.elim c a) ▸ Subset.rfl)

private theorem convex_crossingOpenHalf (b : ℝ) (s : Bool) :
    Convex ℝ (crossingOpenHalf b s) := by
  cases s <;> exact convex_Ioo _ _

/-- Re-center the same actual open quadrant at a point of its closure
inside the window. All sufficiently small traces stay connected.
The resulting side is represented by the actual same open material set. -/
public noncomputable def recenteredCrossingBank
    (f : ConnectedComponents ↥U) {b : ℝ} (hb : 0 < b) (hbR : b ≤ R)
    (a : P.CrossingBankLabel f) {x : M}
    (hxW : x ∈ (P.crossingBanks f b hb hbR).window)
    (hxQ : x ∈ closure ((P.crossingBanks f b hb hbR).bank a)) :
    MaterialCenteredBankFamily (F.finalFace f) x Unit := by
  let B := P.crossingBanks f b hb hbR
  let W := B.window
  let Q := B.bank a
  let K := Ioo (-b) b ×ˢ Ioo (-b) b
  let J := crossingOpenHalf b a.val.1 ×ˢ crossingOpenHalf b a.val.2
  have hW : W = (e).symm '' K := P.crossingBanks_window f hb hbR
  have hQ : Q = (e).symm '' J := P.crossingBanks_bank f hb hbR a
  have hKT : K ⊆ (e).target := box_subset_target P hbR
  have hJT : J ⊆ (e).target := fun _ hz ↦ hKT
    ⟨crossingOpenHalf_subset_box hb _ hz.1,crossingOpenHalf_subset_box hb _ hz.2⟩
  refine ⟨⟨W,B.isOpen_window,hxW,fun _ ↦ Q,fun _ ↦ B.open_bank a,
    fun _ ↦ B.connected_bank a,?_,?_⟩,fun _ ↦ hxQ,?_⟩
  · intro j l hjl
    exact (hjl (Subsingleton.elim _ _)).elim
  · rw [iUnion_const]
    exact P.crossingBank_eq_window_inter_face f hb hbR a
  · intro V hV hxV
    have hxW' : x ∈ W := hxW
    obtain ⟨z,hz,rfl⟩ := hW ▸ hxW'
    have hnear : (e).symm ⁻¹' V ∈ 𝓝 z :=
      ((e).continuousOn_symm.continuousAt ((e).open_target.mem_nhds (hKT hz))).preimage_mem_nhds
        (hV.mem_nhds hxV)
    obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp hnear
    let T := ball z δ ∩ K
    let L := (e).symm '' T
    have hTT : T ⊆ (e).target := inter_subset_right.trans hKT
    have hLO : IsOpen L := (e).isOpen_image_symm_of_subset_target
      (isOpen_ball.inter (isOpen_Ioo.prod isOpen_Ioo)) hTT
    have hxL : (e).symm z ∈ L := ⟨z,⟨mem_ball_self hδ,hz⟩,rfl⟩
    have hLW : L ⊆ V ∩ W := by
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨hB hv.1,hW.symm ▸ mem_image_of_mem _ hv.2⟩
    refine ⟨L,hLO,hxL,hLW,fun _ ↦ ?_⟩
    have hConv : Convex ℝ (T ∩ J) :=
      ((convex_ball z δ).inter ((convex_Ioo _ _).prod (convex_Ioo _ _))).inter
        ((convex_crossingOpenHalf b a.val.1).prod (convex_crossingOpenHalf b a.val.2))
    have hIm : (e).symm '' (T ∩ J) = L ∩ Q := by
      rw [hQ]
      exact image_inter_on (fun v hv w hw heq ↦ (e).symm.injOn (hJT hv) (hTT hw) heq)
    have hNonempty : (L ∩ Q).Nonempty := mem_closure_iff.mp hxQ L hLO hxL
    exact ⟨hNonempty,hIm ▸ hConv.isPreconnected.image _
      ((e).continuousOn_symm.mono (inter_subset_left.trans hTT))⟩

/-- The lift of a point on a crossing bank is the germ of the same
re-centered open quadrant at that point. -/
public noncomputable def crossingBankLift (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) (a : P.CrossingBankLabel f) {x : M}
    (hxW : x ∈ (P.crossingBanks f b hb hbR).window)
    (hxQ : x ∈ closure ((P.crossingBanks f b hb hbR).bank a)) :
    MaterialCutOpen (F.finalFace f) :=
  ⟨⟨x,closure_mono ((P.crossingBank_eq_window_inter_face f hb hbR a).trans_subset
    inter_subset_right) hxQ⟩,MaterialBankGerm.ofBank (P.recenteredCrossingBank f hb hbR a hxW hxQ) ()⟩

public theorem crossingBankLift_project (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) (a : P.CrossingBankLabel f) {x : M}
    (hxW : x ∈ (P.crossingBanks f b hb hbR).window)
    (hxQ : x ∈ closure ((P.crossingBanks f b hb hbR).bank a)) :
    (P.crossingBankLift f hb hbR a hxW hxQ).project.val = x := by
  unfold crossingBankLift
  rfl

/-- The readout of a lifted side is eventual membership in the actual
open quadrant, including at points on its bounding rays. -/
public theorem crossingBankLift_isOn_bank (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) (a : P.CrossingBankLabel f) {x : M}
    (hxW : x ∈ (P.crossingBanks f b hb hbR).window)
    (hxQ : x ∈ closure ((P.crossingBanks f b hb hbR).bank a)) :
    (P.crossingBankLift f hb hbR a hxW hxQ).side.IsOn ((P.crossingBanks f b hb hbR).bank a) := by
  unfold crossingBankLift
  rw [MaterialBankGerm.isOn_ofBank_iff]
  unfold recenteredCrossingBank
  exact Eventually.of_forall fun _ hx ↦ hx

/-- The central lift retains the actual R33 quadrant label. -/
public noncomputable def crossingBankCenter [T2Space M] (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b < R) (a : P.CrossingBankLabel f) :
    MaterialCutOpen (F.finalFace f) :=
  ⟨⟨p,closure_mono ((P.crossingBank_eq_window_inter_face f hb hbR.le a).trans_subset
    inter_subset_right) (P.center_mem_closure_crossingBank f hb hbR a)⟩,
    MaterialBankGerm.ofBank (P.centeredCrossingBanks f b hb hbR) a⟩

/-- The endpoint of a crossing-bank lift is determined by actual
open-set germs. The limit uses the cut-open topology and the eventual
open-set inclusion at the center, rather than physical closure alone. -/
public theorem tendsto_crossingBankLift [T2Space M] (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b < R) (a : P.CrossingBankLabel f)
    {X : Type*} {l : Filter X} {g : X → M} (hg : Tendsto g l (𝓝 p))
    (hW : ∀ v, g v ∈ (P.crossingBanks f b hb hbR.le).window)
    (hQ : ∀ v, g v ∈ closure ((P.crossingBanks f b hb hbR.le).bank a)) :
    Tendsto (fun v ↦ P.crossingBankLift f hb hbR.le a (hW v) (hQ v)) l
      (𝓝 (P.crossingBankCenter f hb hbR a)) := by
  let B := P.crossingBanks f b hb hbR.le
  let Q := B.bank a
  let C := P.crossingBankCenter f hb hbR a
  apply _root_.tendsto_nhds.mpr
  intro O hO hCO
  obtain ⟨V,T,hVO,_,hRead,hSub⟩ := MaterialCutOpen.isOpen_iff_lifts.mp hO C hCO
  have hpV : p ∈ V := hRead.1
  have hCOn : ∀ᶠ z in 𝓝 p, z ∈ Q → z ∈ T := by
    have h := hRead.2
    unfold C crossingBankCenter at h
    rw [MaterialBankGerm.isOn_ofBank_iff] at h
    unfold centeredCrossingBanks at h
    exact h
  obtain ⟨W,hWI,hWO,hpW⟩ := eventually_nhds_iff.mp hCOn
  filter_upwards [hg.eventually (hVO.mem_nhds hpV),hg.eventually (hWO.mem_nhds hpW)] with v hv hw
  apply hSub
  refine ⟨(P.crossingBankLift_project f hb hbR.le a (hW v) (hQ v)).symm ▸ hv,?_⟩
  have hOn := P.crossingBankLift_isOn_bank f hb hbR.le a (hW v) (hQ v)
  have hInW : W ∈ 𝓝 (P.crossingBankLift f hb hbR.le a (hW v) (hQ v)).project.val :=
    hWO.mem_nhds ((P.crossingBankLift_project f hb hbR.le a (hW v) (hQ v)).symm ▸ hw)
  exact MaterialBankGerm.isOn_mono ((MaterialBankGerm.isOn_inter_nhds_iff hInW).mpr hOn)
    (fun z hz ↦ hWI z hz.2 hz.1)

/-- The two ray incidences at a bank label are two distinct physical
directions. -/
public theorem crossingRayBounds_eq_pair (a : Bool × Bool) :
    {ray | crossingRayBounds a ray} = ({(false,a.1),(true,a.2)} : Set (Bool × Bool)) ∧
      (false,a.1) ≠ (true,a.2) := by
  exact ⟨by ext; rfl, fun h ↦ Bool.false_ne_true (congrArg Prod.fst h)⟩

/-- Read both incident edge tails in the common physical subdivision.
For either incident ray the lift of the outgoing tail, or equivalently
of the reversed incoming tail, converges to the same chosen bank germ.
The other two refined tails do not lie in the physical bank closure. -/
public theorem exists_refinedCrossingBank_endpoint_germ_limits [T2Space M]
    {ι : Type*} [Finite ι] {γ : ι → ℝ → M} {marks : Set M} {m : ι → ℕ}
    {q : ∀ j, Fin (m j+1) → ℝ}
    (data : MaterialIntervalSubdivision γ marks m q)
    (hCarrier : (⋃ d : Σ j, Fin (m j), periodicGraphClosedEdge γ q d) =
      D.graph ∪ ⋃ d : F.Cut, F.path d '' I)
    (hp : p ∈ periodicGraphVertices γ q) (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b < R) (a : P.CrossingBankLabel f) :
    let B := P.crossingBanks f b hb hbR.le
    let path := slitDirectedEdgePath (materialSlitEdgePath γ q)
    ∃ E : (Bool × Bool) ≃
      {d : (Σ j, Fin (m j)) × Bool // periodicEdgeEndpoint γ q d = p},
      ∀ ray, ∃ (η : ℝ) (_hη : 0 < η) (hη1 : η ≤ 1),
        let τ (u : ↥(Ioo (0 : ℝ) η)) : I :=
          ⟨u.val, u.property.1.le, u.property.2.le.trans hη1⟩
        let z (u : ↥(Ioo (0 : ℝ) η)) := path (E ray).val (τ u)
        (∀ u, z u ∈ closure (B.bank a) ↔ crossingRayBounds a.val ray) ∧
          (crossingRayBounds a.val ray →
            ∃ L : ↥(Ioo (0 : ℝ) η) → MaterialCutOpen (F.finalFace f),
              (∀ u, (L u).project.val = z u ∧
                (L u).project.val = path (slitDartReverse _ (E ray).val) (unitInterval.symm (τ u)) ∧
                (L u).side.IsOn (B.bank a)) ∧
              Tendsto L (Filter.comap Subtype.val (𝓝 (0 : ℝ)))
                (𝓝 (P.crossingBankCenter f hb hbR a))) := by
  intro B path
  have hLoc (z : M) (hz : z ∈ (e).source) :
      z ∈ (⋃ d : Σ j, Fin (m j), periodicGraphClosedEdge γ q d) ↔
      z ∈ ⋃ l : Option (Fin D.n), {v | D.score l v = 0} := by
    change z ∈ (⋃ d : Σ j, Fin (m j), periodicGraphClosedEdge γ q d) ↔ z ∈ D.graph
    rw [hCarrier]
    exact or_iff_left_of_imp (fun h ↦ (disjoint_left.mp P.disjoint_slits hz h).elim)
  obtain ⟨E,hE⟩ := data.exists_crossing_endpointEquiv P.crossing hp hLoc hb hbR
  refine ⟨E,fun ray ↦ ?_⟩
  obtain ⟨ε,hε,hεb,hMap⟩ := hE ray
  let rayPath (t : ℝ) := (e).symm (crossingChartSignedAxisPoint ray t)
  have hRay : ContinuousOn rayPath (Icc 0 ε) :=
    (e).continuousOn_symm.comp (continuous_signedAxisPoint ray).continuousOn
      (fun t ht ↦ P.crossing.target_eq.symm ▸ signedAxisPoint_mem_box (hεb.trans_lt hbR) hε ray ht)
  have hStart : rayPath 0 = p := by
    dsimp only [rayPath]
    rw [signedAxisPoint_zero]
    exact inv_center P
  obtain ⟨η,hη,hη1,hTail⟩ := data.exists_directedTail_subset_materialRay (E ray).val hε hRay
    (hStart.trans (E ray).property.symm) hMap
  refine ⟨η,hη,hη1,?_⟩
  intro τ z
  have hCoord (t : ↥(Ioo (0 : ℝ) η)) : ∃ u ∈ Ioo 0 b, rayPath u = z t := by
    obtain ⟨u,hu,he⟩ := hTail (τ t) t.property
    exact ⟨u,⟨hu.1,hu.2.trans_le hεb⟩,he⟩
  have hW (t : ↥(Ioo (0 : ℝ) η)) : z t ∈ B.window := by
    obtain ⟨u,hu,he⟩ := hCoord t
    exact he ▸ P.signedRay_mem_crossingWindow f hb hbR.le ray hu
  have hInc (t : ↥(Ioo (0 : ℝ) η)) :
      z t ∈ closure (B.bank a) ↔ crossingRayBounds a.val ray := by
    obtain ⟨u,hu,he⟩ := hCoord t
    exact (iff_of_eq (congrArg (fun x : M ↦ x ∈ closure (B.bank a)) he.symm)).trans
      (P.signedRay_mem_closure_crossingBank_iff f hb hbR a ray hu)
  refine ⟨hInc,fun hAd ↦ ?_⟩
  have hQ (t : ↥(Ioo (0 : ℝ) η)) : z t ∈ closure (B.bank a) := (hInc t).mpr hAd
  let L (t : ↥(Ioo (0 : ℝ) η)) := P.crossingBankLift f hb hbR.le a (hW t) (hQ t)
  refine ⟨L,fun t ↦ ?_,?_⟩
  · have hP : (L t).project.val = z t := P.crossingBankLift_project f hb hbR.le a (hW t) (hQ t)
    refine ⟨hP,hP.trans ?_,P.crossingBankLift_isOn_bank f hb hbR.le a (hW t) (hQ t)⟩
    dsimp only [z,path]
    rw [slitDirectedEdgePath_reverse,unitInterval.symm_symm]
  · apply P.tendsto_crossingBankLift f hb hbR a _ hW hQ
    have hτ : Tendsto τ (Filter.comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 (0 : I)) := by
      apply tendsto_subtype_rng.mpr
      exact tendsto_comap
    have hE0 : path (E ray).val 0 = p :=
      (data.directedPath_start (E ray).val).trans (E ray).property
    rw [← hE0]
    exact ((data.directedPath_embedding (E ray).val).continuous.tendsto 0).comp hτ

/-- At the original ball boundary the selected quadrant uses the
negative sign on the ball-boundary score. On the other active level
this keeps precisely the ray pointing into the original ball. -/
public theorem crossingBank_inward_ray_of_boundary (f : ConnectedComponents ↥U)
    (a : P.CrossingBankLabel f) :
    (i = none → crossingRayBounds a.val (false,false) ∧ ¬ crossingRayBounds a.val (false,true)) ∧
    (k = none → crossingRayBounds a.val (true,false) ∧ ¬ crossingRayBounds a.val (true,true)) := by
  have hAd := a.property.1
  have hSep : i ≠ k := by
    intro he
    have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_neg_of_pos P.crossing.radius_pos,P.crossing.radius_pos⟩
    have hR : (R/2 : ℝ) ∈ Ioo (-R) R :=
      ⟨(neg_neg_of_pos P.crossing.radius_pos).trans (half_pos P.crossing.radius_pos),
        half_lt_self P.crossing.radius_pos⟩
    have hT : ((0 : ℝ), R/2) ∈ (e).target := P.crossing.target_eq.symm ▸ ⟨h0,hR⟩
    have h := P.crossing.coordinate_eq ((e).map_target hT)
    rw [(e).right_inv hT] at h
    have he' := congrArg (fun l ↦ D.score l ((e).symm (0,R/2))) he
    have h' := ((congrArg Prod.fst h).trans he').trans (congrArg Prod.snd h).symm
    exact (half_pos P.crossing.radius_pos).ne' h'.symm
  constructor
  · intro hI
    have hs : a.val.1 = false := by simpa [crossingSectorAdmissible,hI] using hAd
    simp [crossingRayBounds,hs]
  · intro hK
    have hI : i ≠ none := fun h ↦ hSep (h.trans hK.symm)
    have ht : a.val.2 = false := by simpa [crossingSectorAdmissible,hI,hK] using hAd
    simp [crossingRayBounds,ht]

/-- On the chosen open quadrant and its local closure there is just one
physical lift over each point. This identifies any previously supplied
lift with the quadrant lift by its actual open-bank germ. -/
public theorem eq_crossingBankLift_of_project (f : ConnectedComponents ↥U)
    {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) (a : P.CrossingBankLabel f) {x : M}
    (hxW : x ∈ (P.crossingBanks f b hb hbR).window)
    (hxQ : x ∈ closure ((P.crossingBanks f b hb hbR).bank a))
    (q : MaterialCutOpen (F.finalFace f)) (hq : q.project.val = x) :
    q = P.crossingBankLift f hb hbR a hxW hxQ := by
  rcases q with ⟨⟨z,hz⟩,g⟩
  change z = x at hq
  subst z
  let C := P.recenteredCrossingBank f hb hbR a hxW hxQ
  obtain ⟨u,hu,_⟩ := g.existsUnique_isOn_bank C.banks C.banks.mem_window
  cases u
  have he := g.eq_of_isOn_centered_bank C () hu
  unfold crossingBankLift
  rw [he]

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement.FinalCrossingPatch
