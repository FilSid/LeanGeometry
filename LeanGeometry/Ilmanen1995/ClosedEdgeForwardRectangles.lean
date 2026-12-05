module

public import LeanGeometry.Ilmanen1995.StrictClosedInwardTrack
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-! # Single smooth material collar rectangles along the stored closed edges -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Metric Set Topology
open scoped ComplexConjugate Topology

local notation "I" => unitInterval
local notation "J₀" => Icc (0 : ℝ) 1

private theorem exists_patched_track
    {B : Type*} [TopologicalSpace B]
    (p : B → ℂ) (b : I → B) (hb : Continuous b)
    (γ : ℝ → ℂ) {D : Set ℝ} (hD : IsOpen D) (hID : J₀ ⊆ D)
    (hγ : ContDiffOn ℝ 2 γ D) (hRead : ∀ t : I, γ t.val = p (b t))
    (v : B → ℂ)
    (hLocal : ∀ q : B, ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ v =ᶠ[𝓝 q] g ∘ p) :
    ∃ P : ℝ × ℝ → ℂ, EqOn P (closedEdgeInwardTrack γ b v) (J₀ ×ˢ (univ : Set ℝ)) ∧
      ∀ z ∈ J₀ ×ˢ (univ : Set ℝ), ContDiffAt ℝ 2 P z := by
  let track := closedEdgeInwardTrack γ b v
  have h0 : (0 : ℝ) ∈ J₀ := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ J₀ := ⟨zero_le_one,le_rfl⟩
  obtain ⟨O₀,P₀,hO₀,h00,hC₀,_,hRead₀⟩ :=
    exists_closedEdgeInwardTrack_extension p b hb γ hD hID hγ hRead v hLocal h0 0
  obtain ⟨O₁,P₁,hO₁,h11,hC₁,_,hRead₁⟩ :=
    exists_closedEdgeInwardTrack_extension p b hb γ hD hID hγ hRead v hLocal h1 0
  let P (z : ℝ × ℝ) := if z.1 < 0 then P₀ z else if 1 < z.1 then P₁ z else track z
  have hP : EqOn P track (J₀ ×ˢ (univ : Set ℝ)) := by
    intro z hz
    simp only [P,ite_eq_right (not_lt_of_ge hz.1.1),ite_eq_right (not_lt_of_ge hz.1.2)]
  refine ⟨P,hP,?_⟩
  rintro ⟨t,s⟩ hts
  have ht : t ∈ J₀ := hts.1
  by_cases ht0 : t = 0
  · subst t
    have hOp : IsOpen (O₀ ×ˢ (univ : Set ℝ)) := hO₀.prod isOpen_univ
    have hAt := (hC₀ (0,s) ⟨h00,mem_univ s⟩).contDiffAt
      (hOp.mem_nhds ⟨h00,mem_univ s⟩)
    apply hAt.congr_of_eventuallyEq
    have hN : O₀ ∩ Iio 1 ∈ 𝓝 (0 : ℝ) :=
      (hO₀.inter isOpen_Iio).mem_nhds ⟨h00,zero_lt_one⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hN] with z hz
    change z.1 ∈ O₀ ∩ Iio 1 at hz
    by_cases hz0 : z.1 < 0
    · exact ite_eq_left hz0
    · calc
        P z = track z := hP ⟨⟨le_of_not_gt hz0,hz.2.le⟩,mem_univ _⟩
        _ = P₀ z := (hRead₀ ⟨⟨hz.1,⟨le_of_not_gt hz0,hz.2.le⟩⟩,mem_univ _⟩).symm
  by_cases ht1 : t = 1
  · subst t
    have hOp : IsOpen (O₁ ×ˢ (univ : Set ℝ)) := hO₁.prod isOpen_univ
    have hAt := (hC₁ (1,s) ⟨h11,mem_univ s⟩).contDiffAt
      (hOp.mem_nhds ⟨h11,mem_univ s⟩)
    apply hAt.congr_of_eventuallyEq
    have hN : O₁ ∩ Ioi 0 ∈ 𝓝 (1 : ℝ) :=
      (hO₁.inter isOpen_Ioi).mem_nhds ⟨h11,zero_lt_one⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hN] with z hz
    change z.1 ∈ O₁ ∩ Ioi 0 at hz
    by_cases hz1 : 1 < z.1
    · simp only [P,ite_eq_right (not_lt_of_ge hz.2.le),ite_eq_left hz1]
    · calc
        P z = track z := hP ⟨⟨hz.2.le,le_of_not_gt hz1⟩,mem_univ _⟩
        _ = P₁ z := (hRead₁ ⟨⟨hz.1,⟨hz.2.le,le_of_not_gt hz1⟩⟩,mem_univ _⟩).symm
  · obtain ⟨O,Q,hO,htO,_,hQ,hReadQ⟩ :=
      exists_closedEdgeInwardTrack_extension p b hb γ hD hID hγ hRead v hLocal ht s
    apply hQ.congr_of_eventuallyEq
    have hN : O ∩ Ioo (0 : ℝ) 1 ∈ 𝓝 t :=
      (hO.inter isOpen_Ioo).mem_nhds ⟨htO,lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hN] with z hz
    change z.1 ∈ O ∩ Ioo (0 : ℝ) 1 at hz
    have hzI := Ioo_subset_Icc_self hz.2
    exact (hP ⟨hzI,mem_univ _⟩).trans (hReadQ ⟨⟨hz.1,hzI⟩,mem_univ _⟩).symm

private theorem conjugate_column_im_ne_zero_at_zero
    {B : Type*} (b : I → B) (γ : ℝ → ℂ) (v : B → ℂ)
    (P : ℝ × ℝ → ℂ) {x : ℝ} (hx : x ∈ J₀)
    (hP : DifferentiableAt ℝ P (x,0))
    (hEq : EqOn P (closedEdgeInwardTrack γ b v) (J₀ ×ˢ (univ : Set ℝ)))
    (hDet : (conj (derivWithin γ J₀ x) * closedEdgeInwardDirection b v x).im ≠ 0) :
    (conj (fderiv ℝ P (x,0) (1,0)) * fderiv ℝ P (x,0) (0,1)).im ≠ 0 := by
  have hE : EqOn P (closedEdgeInwardTrack γ b v) (((univ : Set ℝ) ∩ J₀) ×ˢ (univ : Set ℝ)) :=
    hEq.mono (prod_mono_left inter_subset_right)
  obtain ⟨hHoriz,hVert⟩ :=
    fderiv_closedEdgeInwardTrack_extension_basis b γ v hx isOpen_univ (mem_univ x) P hP hE
  have hZero : (fun t ↦ closedEdgeInwardTrack γ b v (t,0)) = γ :=
    funext fun t ↦ by simp only [closedEdgeInwardTrack,zero_smul,add_zero]
  rwa [hHoriz,hVert,hZero]

private theorem closedEdge_zero_section_rectangle_subset_cthickening
    {r : ℝ} (hr : 0 < r) :
    Ioo (-r) (1+r) ×ˢ Ioo (-r) r ⊆
      cthickening r (J₀ ×ˢ ({0} : Set ℝ)) := by
  rintro ⟨t,s⟩ h
  have hs : dist s 0 ≤ r := by
    rw [Real.dist_eq,sub_zero]
    exact (abs_lt.mpr h.2).le
  by_cases ht0 : t < 0
  · apply mem_cthickening_of_dist_le (y := (0,0))
    · exact ⟨⟨le_rfl,zero_le_one⟩,mem_singleton _⟩
    · rw [Prod.dist_eq]
      refine max_le ?_ hs
      rw [Real.dist_eq,sub_zero,abs_of_neg ht0]
      exact (neg_lt.mp h.1.1).le
  by_cases ht1 : 1 < t
  · apply mem_cthickening_of_dist_le (y := (1,0))
    · exact ⟨⟨zero_le_one,le_rfl⟩,mem_singleton _⟩
    · rw [Prod.dist_eq]
      refine max_le ?_ hs
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht1)]
      linarith [h.1.2]
  · apply mem_cthickening_of_dist_le (y := (t,0))
    · exact ⟨⟨le_of_not_gt ht0,le_of_not_gt ht1⟩,mem_singleton _⟩
    · rw [Prod.dist_eq,dist_self]
      exact max_le hr.le hs

/-- With a strict common physical field on the actual labelled visits,
each edge admits one full smooth forward rectangle. A common positive
width and thickness suffice for all edges, including the extensions
beyond both edge endpoints. The readout on the whole original edge is
the literal inward track in its stored parameter. -/
public theorem exists_uniform_invertible_forwardRectangles_on_visits
    {X B J : Type*} [TopologicalSpace X] [TopologicalSpace B] [Finite J]
    (p : X → ℂ) (V : Set X) (i : B → X) (hi : Continuous i)
    (b : J → I → B) (hb : ∀ j, Continuous (b j))
    (hbV : ∀ j t, i (b j t) ∉ V)
    (hGraph : ∀ q ∉ V, Nonempty (PhysicalBoundaryGraph p V q))
    (γ : J → ℝ → ℂ) (D : J → Set ℝ) (hD : ∀ j, IsOpen (D j))
    (hID : ∀ j, J₀ ⊆ D j) (hγ : ∀ j, ContDiffOn ℝ 2 (γ j) (D j))
    (hRead : ∀ j (t : I), γ j t.val = p (i (b j t)))
    (hRegular : ∀ j, ∀ t ∈ J₀, derivWithin (γ j) J₀ t ≠ 0)
    (v : B → ℂ) (hv : ∀ q : B, i q ∉ V → IsStrictMaterialInward p V (i q) (v q))
    (hLocal : ∀ q : B, ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ v =ᶠ[𝓝 q] g ∘ (p ∘ i)) :
    ∃ r : ℝ, 0 < r ∧ ∃ P : J → ℝ × ℝ → ℂ,
      ∀ j, let R := Ioo (-r) (1+r) ×ˢ Ioo (-r) r
        ContDiffOn ℝ 2 (P j) R ∧
          (∀ z ∈ R, Bijective (fderiv ℝ (P j) z)) ∧
          EqOn (P j) (closedEdgeInwardTrack (γ j) (b j) v) (J₀ ×ˢ (univ : Set ℝ)) := by
  classical
  choose P hEq hC using fun j ↦ exists_patched_track (p ∘ i) (b j) (hb j)
    (γ j) (hD j) (hID j) (hγ j) (hRead j) v hLocal
  let U (j : J) : Set (ℝ × ℝ) := {z | ContDiffAt ℝ 2 (P j) z}
  let Q (j : J) (z : ℝ × ℝ) :=
    (conj (fderiv ℝ (P j) z (1,0)) * fderiv ℝ (P j) z (0,1)).im
  let W (j : J) := U j ∩ {z | Q j z ≠ 0}
  have hU (j : J) : IsOpen (U j) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change ContDiffAt ℝ 2 (P j) z at hz
    exact hz.eventually (by norm_num)
  have hQS (j : J) : ContinuousOn (Q j) (U j) := by
    have hSmooth : ContDiffOn ℝ 2 (P j) (U j) := fun z hz ↦
      (show ContDiffAt ℝ 2 (P j) z from hz).contDiffWithinAt
    have hDer := hSmooth.continuousOn_fderiv_of_isOpen (hU j) (by norm_num)
    have he₁ : ContinuousOn (fun z ↦ fderiv ℝ (P j) z (1,0)) (U j) :=
      hDer.clm_apply continuousOn_const
    have he₂ : ContinuousOn (fun z ↦ fderiv ℝ (P j) z (0,1)) (U j) :=
      hDer.clm_apply continuousOn_const
    exact Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn he₁).mul he₂)
  have hW (j : J) : IsOpen (W j) := (hQS j).isOpen_inter_preimage (hU j) isClosed_singleton.isOpen_compl
  let K := J₀ ×ˢ ({0} : Set ℝ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKW (j : J) : K ⊆ W j := by
    rintro ⟨t,s⟩ hts
    have hs : s = 0 := hts.2
    subst s
    have ht : t ∈ J₀ := hts.1
    have hSmooth : ContDiffAt ℝ 2 (P j) (t,0) := hC j _ ⟨ht,mem_univ _⟩
    obtain ⟨G⟩ := hGraph (i (b j ⟨t,ht⟩)) (hbV j ⟨t,ht⟩)
    have hNe := G.closedEdge_inwardDet_ne_zero_of_strictMaterialInward
      (i ∘ b j) (hi.comp (hb j)) (hbV j) (γ j) (hRead j) ht rfl
      ((hγ j).differentiableOn (by norm_num) _ (hID j ht) |>.mono (hID j)) (hRegular j t ht)
      (hv (b j ⟨t,ht⟩) (hbV j ⟨t,ht⟩))
    have hNe' : (conj (derivWithin (γ j) J₀ t) * closedEdgeInwardDirection (b j) v t).im ≠ 0 := by
      change (conj (derivWithin (γ j) J₀ t) * v (b j (projIcc 0 1 zero_le_one t))).im ≠ 0
      rwa [projIcc_of_mem _ ht]
    exact ⟨hSmooth,conjugate_column_im_ne_zero_at_zero (b j) (γ j) v (P j) ht
      (hSmooth.differentiableAt (by norm_num)) (hEq j) hNe'⟩
  have hKI : K ⊆ ⋂ j, W j := subset_iInter hKW
  obtain ⟨r,hr,hrW⟩ := hK.exists_cthickening_subset_open (isOpen_iInter_of_finite hW) hKI
  refine ⟨r,hr,P,fun j ↦ ⟨?_,?_,hEq j⟩⟩
  · intro z hz
    have hAll := hrW (closedEdge_zero_section_rectangle_subset_cthickening hr hz)
    exact (show ContDiffAt ℝ 2 (P j) z from (mem_iInter.mp hAll j).1).contDiffWithinAt
  · intro z hz
    have hAll := hrW (closedEdge_zero_section_rectangle_subset_cthickening hr hz)
    exact bijective_realPlaneMap_of_im_conj_mul_ne_zero _ (mem_iInter.mp hAll j).2

end LeanGeometry.Ilmanen1995
