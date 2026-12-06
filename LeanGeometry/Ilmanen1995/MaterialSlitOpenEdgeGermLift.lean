module

public import LeanGeometry.Ilmanen1995.MaterialSlitOpenEdgeGermLiftStraight
public import LeanGeometry.Ilmanen1995.MaterialSlitFinalSectorPatchesOpenEdge
import all LeanGeometry.Ilmanen1995.MaterialSlitFinalSectorPatches
import all LeanGeometry.Ilmanen1995.MaterialSlitLocalRays

/-! # The two fixed signed material germs on an actual internal slit edge -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open AffineMap Filter Function Metric Set Topology
open scoped Topology

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} (p : ∀ i, Fin (n i+1) → ℝ)
  (f : ConnectedComponents ↥U)

/-- An actual refined slit in a fixed original material face. The first
label selects the original chord and the second selects its subedge. -/
public abbrev RefinedSlitIndex := Σ j : Fin (F.cuts f).length, Fin (n (Sum.inr ⟨f,j⟩))

local notation "K" => RefinedSlitIndex F (n := n) f
local notation "Γ" => Sum.elim α F.path
local notation "E" => Σ i, Fin (n i)
local notation "lift" => fun d : K ↦ (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : E)
local notation "Graph" => (⋃ d : E, periodicGraphClosedEdge Γ p d)
local notation "C" => connectedComponentIn U (Subtype.val (F.representative f))

/-- The physical open edge of this common-subdivision label. -/
@[expose] public noncomputable def refinedSlitOpenEdge (d : K) : Set M :=
  periodicGraphOpenEdge Γ p (lift d)

/-- The fixed sign set in the original cut chart, read using the
ordered endpoints of the actual refined edge. The positive side has
positive imaginary coordinate after mapping the chord to [0,1]. -/
@[expose] public noncomputable def refinedSlitSignedSide (d : K) (b : Bool) : Set M :=
  let c := F.chart f
  let a := c (periodicEdgeEndpoint Γ p (lift d,false))
  let z := c (periodicEdgeEndpoint Γ p (lift d,true))
  {y | if b then 0 < ((c y-a)/(z-a)).im else ((c y-a)/(z-a)).im < 0}

omit [T2Space M] in
/-- The two signs are disjoint in material points, independently of
which open edge point is used to compute a germ. -/
public theorem disjoint_refinedSlitSignedSide (d : K) :
    Disjoint (F.refinedSlitSignedSide α p f d false) (F.refinedSlitSignedSide α p f d true) := by
  refine disjoint_left.mpr fun _ hy hz ↦ ?_
  change _ < (0 : ℝ) at hy
  change (0 : ℝ) < _ at hz
  exact (not_lt_of_ge hz.le) hy

variable (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)

include data in
omit [T2Space M] in
set_option maxHeartbeats 1000000 in
/-- On the whole open actual subedge, the centered two-bank families
are cut out by the same signed coordinate in the original chart. The
window is obtained by excluding every other closed edge of the common
subdivision and keeping an open interval inside the selected chord. -/
public theorem exists_centered_banks_on_refinedSlitOpenEdge [Finite ι]
    [Finite (ConnectedComponents ↥U)] (hU : IsOpen U)
    (hOutside : ∀ i, Disjoint (α i '' Icc (0 : ℝ) 1) U)
    (d : K) {x : M} (hx : x ∈ F.refinedSlitOpenEdge α p f d) :
    ∃ B : MaterialCenteredBankFamily (F.finalFace f) x Bool,
      ∀ b, B.banks.bank b = B.banks.window ∩ F.refinedSlitSignedSide α p f d b := by
  let i := (lift d).1
  let c := F.chart f
  let a := c (periodicEdgeEndpoint Γ p (lift d,false))
  let b := c (periodicEdgeEndpoint Γ p (lift d,true))
  obtain ⟨hne,hTarget,hClosed,hOpen⟩ := refinedSlit_in_chart F α data f d
  change a ≠ b at hne
  change segment ℝ a b ⊆ c.target at hTarget
  change periodicGraphClosedEdge Γ p (lift d) = c.symm '' segment ℝ a b at hClosed
  change periodicGraphOpenEdge Γ p (lift d) = c.symm '' openSegment ℝ a b at hOpen
  have hxC : x ∈ C := by
    obtain ⟨t,ht,rfl⟩ := hx
    have hl : 0 ≤ p i d.2.castSucc :=
      (data.ordered i).2.2.1 ▸ (data.ordered i).2.1.monotone (Fin.zero_le _)
    have hr : p i d.2.succ ≤ 1 :=
      (data.ordered i).2.2.2 ▸ (data.ordered i).2.1.monotone (Fin.le_last _)
    exact F.open_path_subset_face ⟨f,d.1⟩ ⟨t,⟨hl.trans_lt ht.1,ht.2.trans_le hr⟩,rfl⟩
  have hw : b-a ≠ 0 := sub_ne_zero.mpr hne.symm
  let L : (ℝ × ℝ) ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph.trans
    ((Homeomorph.mulRight₀ (b-a) hw).trans (Homeomorph.addLeft a))
  let e : OpenPartialHomeomorph (ℝ × ℝ) M := L.transOpenPartialHomeomorph c.symm
  have hLine (t : ℝ) : L (t,0) = lineMap a b t := by
    change a + Complex.equivRealProdCLM.symm (t,0) * (b-a) = _
    rw [Complex.equivRealProdCLM_symm_apply, lineMap_apply_module']
    simp [Complex.real_smul, add_comm]
  have hRead (y : M) : (e.symm y).2 = ((c y-a)/(b-a)).im := by
    change ((-a + c y) * (b-a)⁻¹).im = _
    rw [add_comm (-a), ← sub_eq_add_neg, div_eq_mul_inv]
  obtain ⟨z,hz,hzx⟩ : x ∈ c.symm '' openSegment ℝ a b := hOpen ▸ hx
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨s,hs,rfl⟩ := hz
  have hS : (s,0) ∈ e.source := by
    change L (s,0) ∈ c.target
    rw [hLine]
    exact hTarget (lineMap_mem_segment ℝ a b (Ioo_subset_Icc_self hs))
  have hEx : e (s,0) = x := by
    change c.symm (L (s,0)) = x
    rwa [hLine]
  let W := U ∩ ⋂ j : {j : E // j ≠ lift d}, (periodicGraphClosedEdge Γ p j.val)ᶜ
  have hClosedEdge (j : E) : IsClosed (periodicGraphClosedEdge Γ p j) := by
    rw [← data.carrier j,image_eq_range]
    exact (data.embed j).isClosed_range
  have hW : IsOpen W := hU.inter
    (isOpen_iInter_of_finite fun j ↦ (hClosedEdge j.val).isOpen_compl)
  have hxW : x ∈ W := by
    refine ⟨connectedComponentIn_subset U _ hxC, mem_iInter.mpr ?_⟩
    intro j
    exact fun hj ↦ disjoint_left.mp (data.avoids_other (lift d) j.val j.property.symm) hx hj
  let T : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo 0 1
  have hWN : e.source ∩ (e ⁻¹' W ∩ T) ∈ 𝓝 ((s,0) : ℝ × ℝ) :=
    inter_mem (e.open_source.mem_nhds hS) (inter_mem
      ((e.continuousAt hS).preimage_mem_nhds (hEx.symm ▸ hW.mem_nhds hxW))
      ((isOpen_Ioo.preimage continuous_fst).mem_nhds hs))
  obtain ⟨r,hr,hSmall⟩ := Metric.mem_nhds_iff.mp hWN
  let Q : Set (ℝ × ℝ) := ball (s,0) r
  have hQ : Q ⊆ e.source := hSmall.trans inter_subset_left
  have hQU : e '' Q ⊆ U := by
    rintro _ ⟨w,hw,rfl⟩
    exact (hSmall hw).2.1.1
  have hQC : e '' Q ⊆ C := by
    have hPre := (convex_ball ((s,0) : ℝ × ℝ) r).isPreconnected.image e (e.continuousOn.mono hQ)
    rw [connectedComponentIn_eq hxC]
    exact hPre.subset_connectedComponentIn ⟨(s,0),mem_ball_self hr,hEx⟩ hQU
  have hAxis (w : ℝ × ℝ) (hwQ : w ∈ Q) : e w ∈ Graph ↔ w.2 = 0 := by
    constructor
    · intro hG
      obtain ⟨j,hj⟩ := mem_iUnion.mp hG
      have hJ : j = lift d := by
        by_contra hj'
        exact mem_iInter.mp (hSmall hwQ).2.1.2 ⟨j,hj'⟩ hj
      subst j
      rw [hClosed,segment_eq_image_lineMap] at hj
      obtain ⟨y,⟨t,ht,rfl⟩,he⟩ := hj
      have hLt : L (t,0) ∈ c.target := by rw [hLine]; exact hTarget (lineMap_mem_segment ℝ a b ht)
      have he' : e (t,0) = e w := by
        change c.symm (L (t,0)) = e w
        rwa [hLine]
      exact (congrArg Prod.snd (e.injOn hLt (hQ hwQ) he')).symm
    · intro h2
      refine mem_iUnion.mpr ⟨lift d,image_mono Ioo_subset_Icc_self ?_⟩
      change e w ∈ periodicGraphOpenEdge Γ p (lift d)
      rw [hOpen,openSegment_eq_image_lineMap]
      refine ⟨L (w.1,0), ⟨w.1,(hSmall hwQ).2.2,(hLine _).symm⟩,?_⟩
      change c.symm (L (w.1,0)) = c.symm (L w)
      exact congrArg (c.symm ∘ L) (Prod.ext rfl h2.symm)
  have hCut (w : ℝ × ℝ) (hwQ : w ∈ Q) : e w ∈ F.finalFace f ↔ w.2 ≠ 0 := by
    have hU' : e w ∈ U := hQU (mem_image_of_mem _ hwQ)
    have hG : e w ∈ Graph ↔ e w ∈ ⋃ j : F.Cut, F.path j '' Icc (0 : ℝ) 1 :=
      graph_mem_iff_slits_of_mem_original F α data hOutside hU'
    rw [F.finalFace_eq_inter_finalRegion]
    refine ⟨fun hm h0 ↦ hm.2.2 (hG.mp ((hAxis w hwQ).mpr h0)),fun h0 ↦ ?_⟩
    exact ⟨hQC (mem_image_of_mem _ hwQ),hQU (mem_image_of_mem _ hwQ),
      fun h ↦ h0 ((hAxis w hwQ).mp (hG.mpr h))⟩
  obtain ⟨B,_,hBanks⟩ := exists_centered_banks_of_horizontal_axis e s r hr hQ hCut
  have hSign (q : Bool) :
      (e.symm ⁻¹' slitUpperLowerHalfPlane q) = F.refinedSlitSignedSide α p f d q := by
    ext y
    cases q <;> simp [slitUpperLowerHalfPlane, refinedSlitSignedSide, hRead, c, a, b]
  have hResult : ∃ B : MaterialCenteredBankFamily (F.finalFace f) (e (s,0)) Bool,
      ∀ q, B.banks.bank q = B.banks.window ∩ F.refinedSlitSignedSide α p f d q :=
    ⟨B,fun q ↦ (hBanks q).trans (congrArg (B.banks.window ∩ ·) (hSign q))⟩
  exact hEx ▸ hResult

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
