module

public import LeanGeometry.Ilmanen1995.MaterialBankGerms

/-! # The two centered sides of a horizontal coordinate slit -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Metric Set Topology
open scoped Topology

/-- In an oriented straight-edge chart, true denotes the upper side. -/
@[expose] public def slitUpperLowerHalfPlane (b : Bool) : Set (ℝ × ℝ) :=
  univ ×ˢ if b then Ioi 0 else Iio 0

private theorem isOpen_halfPlane (b : Bool) : IsOpen (slitUpperLowerHalfPlane b) := by
  cases b
  · exact isOpen_univ.prod isOpen_Iio
  · exact isOpen_univ.prod isOpen_Ioi

private theorem convex_halfPlane (b : Bool) : Convex ℝ (slitUpperLowerHalfPlane b) := by
  cases b
  · exact convex_univ.prod (convex_Iio 0)
  · exact convex_univ.prod (convex_Ioi 0)

private theorem center_in_closure_halfPlane (s : ℝ) (b : Bool) :
    (s,0) ∈ closure (slitUpperLowerHalfPlane b) := by
  cases b <;> simp [slitUpperLowerHalfPlane, closure_prod_eq, closure_Ioi, closure_Iio]

/-- If the face is locally the complement of the chart axis, the fixed
chart signs describe a centered family in that same chart. Shrinking
uses balls in the chart and leaves the two signs unchanged. -/
public theorem exists_centered_banks_of_horizontal_axis {M : Type*} [TopologicalSpace M]
    {A : Set M} (e : OpenPartialHomeomorph (ℝ × ℝ) M) (s r : ℝ) (hr : 0 < r)
    (hR : ball (s,0) r ⊆ e.source)
    (hCut : ∀ w ∈ ball (s,0) r, e w ∈ A ↔ w.2 ≠ 0) :
    ∃ B : MaterialCenteredBankFamily A (e (s,0)) Bool,
      B.banks.window = e '' ball (s,0) r ∧
      ∀ b, B.banks.bank b = B.banks.window ∩ e.symm ⁻¹' slitUpperLowerHalfPlane b := by
  let Q : Set (ℝ × ℝ) := ball (s,0) r
  let H := slitUpperLowerHalfPlane
  let W := e '' Q
  let O (b : Bool) := e '' (Q ∩ H b)
  have hQ : IsOpen Q := isOpen_ball
  have hW : IsOpen W := e.isOpen_image_of_subset_source hQ hR
  have hS : (s,0) ∈ e.source := hR (mem_ball_self hr)
  have hApproach {t : ℝ} (ht : 0 < t) (b : Bool) :
      (s,0) ∈ closure (ball (s,0) t ∩ H b) :=
    isOpen_ball.inter_closure ⟨mem_ball_self ht,center_in_closure_halfPlane s b⟩
  have hConn {t : ℝ} (ht : 0 < t) (htR : t ≤ r) (b : Bool) :
      IsConnected (e '' (ball (s,0) t ∩ H b)) := by
    have hC := (convex_ball (s,0) t).inter (convex_halfPlane b)
    have hNE : (ball (s,0) t ∩ H b).Nonempty := Set.Nonempty.of_closure ⟨_,hApproach ht b⟩
    exact (hC.isConnected hNE).image e (e.continuousOn.mono
      (inter_subset_left.trans ((ball_subset_ball htR).trans hR)))
  have hSign (b : Bool) : O b = W ∩ e.symm ⁻¹' H b := by
    apply subset_antisymm
    · rintro _ ⟨z,⟨hz,hb⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hz,by simpa only [mem_preimage,e.left_inv (hR hz)] using hb⟩
    · rintro _ ⟨⟨z,hz,rfl⟩,hb⟩
      rw [mem_preimage,e.left_inv (hR hz)] at hb
      exact mem_image_of_mem _ ⟨hz,hb⟩
  refine ⟨⟨⟨W,hW,mem_image_of_mem _ (mem_ball_self hr),O,
    fun b ↦ e.isOpen_image_of_subset_source (hQ.inter (isOpen_halfPlane b))
      (inter_subset_left.trans hR),hConn hr le_rfl,?_,?_⟩,?_,?_⟩,rfl,hSign⟩
  · intro i j hij
    refine disjoint_left.mpr ?_
    intro z hi hj
    have hi' := (hSign i ▸ hi).2
    have hj' := (hSign j ▸ hj).2
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact (not_lt_of_ge (show 0 ≤ (e.symm z).2 from hj'.2.le)) hi'.2
    · exact (not_lt_of_ge (show 0 ≤ (e.symm z).2 from hi'.2.le)) hj'.2
    · exact (hij rfl).elim
  · ext z
    constructor
    · intro hz
      obtain ⟨b,w,⟨hw,hb⟩,rfl⟩ := mem_iUnion.mp hz
      refine ⟨mem_image_of_mem _ hw,(hCut w hw).mpr ?_⟩
      cases b
      · exact (show w.2 < 0 from hb.2).ne
      · exact (show 0 < w.2 from hb.2).ne'
    · rintro ⟨⟨w,hw,rfl⟩,hA⟩
      rcases lt_or_gt_of_ne ((hCut w hw).mp hA) with h | h
      · exact mem_iUnion.mpr ⟨false,mem_image_of_mem _ ⟨hw,mem_univ _,h⟩⟩
      · exact mem_iUnion.mpr ⟨true,mem_image_of_mem _ ⟨hw,mem_univ _,h⟩⟩
  · intro b
    have hCont : ContinuousWithinAt e (Q ∩ H b) (s,0) :=
      (e.continuousAt hS).continuousWithinAt
    exact hCont.mem_closure_image (hApproach hr b)
  · intro V hV hxV
    have hVN : e ⁻¹' V ∈ 𝓝 (s,0) :=
      (e.continuousAt hS).preimage_mem_nhds (hV.mem_nhds hxV)
    obtain ⟨δ,hδ,hSmall⟩ := Metric.mem_nhds_iff.mp hVN
    let t := min δ r
    have ht : 0 < t := lt_min hδ hr
    have htR : t ≤ r := min_le_right _ _
    have htQ : ball (s,0) t ⊆ Q := ball_subset_ball htR
    let Y : Set M := e '' ball (s,0) t
    refine ⟨Y,e.isOpen_image_of_subset_source isOpen_ball (htQ.trans hR),
      mem_image_of_mem _ (mem_ball_self ht),?_,?_⟩
    · exact subset_inter (image_subset_iff.mpr ((ball_subset_ball (min_le_left _ _)).trans hSmall))
        (image_mono htQ)
    · intro b
      change IsConnected (Y ∩ O b)
      rw [← e.injOn.image_inter (htQ.trans hR) (inter_subset_left.trans hR)]
      rw [← inter_assoc,inter_eq_left.mpr htQ]
      exact hConn ht htR b

end LeanGeometry.Ilmanen1995
