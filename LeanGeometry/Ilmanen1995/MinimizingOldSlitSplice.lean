module

public import LeanGeometry.Ilmanen1995.StraightSlitTJunction
public import LeanGeometry.Ilmanen1995.MinimizingCrosscutOriginalEdge
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! # The selected side of a minimizing splice at an older material slit -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ

private theorem earlierSegment_subset_prefixComplementComponent
    {U : Set ℂ} {before : List (ℂ × ℂ)} {e : ℂ × ℂ}
    (he : e ∈ before) {x : ℂ} (hx : x ∈ segment ℝ e.1 e.2) :
    segment ℝ e.1 e.2 ⊆ connectedComponentIn (planarCrosscutDomain U before)ᶜ x :=
  (convex_segment (𝕜 := ℝ) e.1 e.2).isPreconnected.subset_connectedComponentIn hx
    (fun _ hz hP ↦ disjoint_left.mp ((planarCrosscutDomain_subset_avoiding U before).2 e he) hP hz)

private theorem dist_minimal_inner_nonpos_segment {A : Set ℂ} {x y z : ℂ}
    (hA : segment ℝ x z ⊆ A) (hDist : ∀ p ∈ A, dist x y ≤ dist p y) :
    ⟪y-x,z-x⟫_ℝ ≤ 0 := by
  apply inner_nonpos_of_dist_minimizing_right_curve
    (γ := lineMap x z) (s := 0) hasDerivWithinAt_lineMap (lineMap_apply_zero _ _) _ hDist
  filter_upwards [Icc_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact hA (lineMap_mem_segment ℝ x z ht)

/-- Every earlier closed slit incident to the selected endpoint stays
in the closed half-plane behind the outgoing minimizer. This includes
other earlier cuts sharing the endpoint. -/
public theorem PlanarCrosscutChainMinimizing.earlierSegment_behind_at_endpoint
    {U : Set ℂ} {before after : List (ℂ × ℂ)} {p q x y : ℂ}
    (hU : IsOpen U) (hChain : ProperPlanarCrosscutChain U (before ++ (p,q) :: after))
    (hMin : PlanarCrosscutChainMinimizing U (before ++ (p,q) :: after))
    (hDir : (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    {e : ℂ × ℂ} (he : e ∈ before) (hx : x ∈ segment ℝ e.1 e.2) :
    ∀ z ∈ segment ℝ e.1 e.2, ⟪y-x,z-x⟫_ℝ ≤ 0 := by
  have hDist : ∀ v ∈ connectedComponentIn (planarCrosscutDomain U before)ᶜ x,
      dist x y ≤ dist v y := by
    obtain ⟨hL,hR⟩ := hMin.min_on_both_endpoint_components_at_step hU hChain rfl
    rcases hDir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hL
    · exact hR
  intro z hz
  exact dist_minimal_inner_nonpos_segment
    ((convex_iff_segment_subset.mp (convex_segment (𝕜 := ℝ) e.1 e.2) hx hz).trans
      (earlierSegment_subset_prefixComplementComponent he hx)) hDist

/-- A genuine minimizing cut meeting the interior of an older straight
slit has perpendicular outgoing direction. -/
public theorem PlanarCrosscutChainMinimizing.orthogonal_at_earlier_openSegment
    {U : Set ℂ} {before after : List (ℂ × ℂ)} {p q x y : ℂ}
    (hU : IsOpen U) (hChain : ProperPlanarCrosscutChain U (before ++ (p,q) :: after))
    (hMin : PlanarCrosscutChainMinimizing U (before ++ (p,q) :: after))
    (hDir : (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    {e : ℂ × ℂ} (he : e ∈ before) (hx : x ∈ openSegment ℝ e.1 e.2) :
    ⟪y-x,e.2-e.1⟫_ℝ = 0 := by
  obtain ⟨s,hs,hxEq⟩ := (openSegment_eq_image_lineMap ℝ e.1 e.2).subset hx
  have hDist : ∀ v ∈ connectedComponentIn (planarCrosscutDomain U before)ᶜ x,
      dist x y ≤ dist v y := by
    obtain ⟨hL,hR⟩ := hMin.min_on_both_endpoint_components_at_step hU hChain rfl
    rcases hDir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hL
    · exact hR
  exact inner_eq_zero_of_dist_minimizing_curve
    (γ := lineMap e.1 e.2) hasDerivAt_lineMap hxEq
    ((isOpen_Ioo.eventually_mem hs).mono fun t ht ↦
      earlierSegment_subset_prefixComplementComponent he (openSegment_subset_segment ℝ _ _ hx)
        (lineMap_mem_segment ℝ _ _ (Ioo_subset_Icc_self ht))) hDist

private theorem prefixDomain_iff_avoids {U : Set ℂ} {before : List (ℂ × ℂ)} {x : ℂ} :
    x ∈ planarCrosscutDomain U before ↔ x ∈ U ∧
      ∀ e ∈ before, x ∉ segment ℝ e.1 e.2 := by
  induction before generalizing U with
  | nil => simp [planarCrosscutDomain]
  | cons e es ih =>
    rw [planarCrosscutDomain, ih]
    simp [and_assoc]

/-- The true prefix before the cut occupies the entire half-rectangle
towards the new segment. After the cut exactly its center ray is
removed there. The other side of the old slit is preserved pointwise.
Earlier incident arms on that side are allowed. -/
public theorem PlanarCrosscutChainMinimizing.exists_earlier_slit_splice_chart
    {U : Set ℂ} {before after : List (ℂ × ℂ)} {p q x y : ℂ}
    (hU : IsOpen U) (hChain : ProperPlanarCrosscutChain U (before ++ (p,q) :: after))
    (hMin : PlanarCrosscutChainMinimizing U (before ++ (p,q) :: after))
    (hDir : (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    {e : ℂ × ℂ} (he : e ∈ before) (hx : x ∈ openSegment ℝ e.1 e.2) :
    let P := planarCrosscutDomain U before
    let Q := P \ segment ℝ p q
    ∃ (V : Set ℂ) (J : StraightSlitTJunction V e.1 e.2 x y),
      V ⊆ U ∧
      (∀ z ∈ slitTJunctionBox J.radius, 0 < z.2 → J.chart z ∈ P) ∧
      (∀ z ∈ slitTJunctionBox J.radius, 0 < z.2 → (J.chart z ∈ Q ↔ z.1 ≠ 0)) ∧
      (∀ z ∈ slitTJunctionBox J.radius, z.2 ≤ 0 → (J.chart z ∈ Q ↔ J.chart z ∈ P)) ∧
      (∀ z ∈ slitTJunctionBox J.radius, z.2 = 0 → J.chart z ∉ P) := by
  intro P Q
  classical
  let K := ⋃ d ∈ before.toFinset.filter (fun d ↦ x ∉ segment ℝ d.1 d.2), segment ℝ d.1 d.2
  let V := U \ K
  have hK : IsClosed K := by
    apply isClosed_biUnion_finset
    intro d hd
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image lineMap_continuous).isClosed
  have hxK : x ∉ K := by
    intro hx'
    obtain ⟨d,hd,hxD⟩ := mem_iUnion₂.mp hx'
    exact (Finset.mem_filter.mp hd).2 hxD
  obtain ⟨l,m,hEq⟩ := List.append_of_mem he
  have hEarlier : ProperPlanarCrosscutChain U (l ++ (e.1,e.2) :: (m ++ (p,q) :: after)) := by
    simpa only [hEq,List.append_assoc,List.cons_append,Prod.eta] using hChain
  have hxU : x ∈ U :=
    (planarCrosscutDomain_subset_avoiding U l).1 (hEarlier.at_step.inside hx)
  have hNew : segment ℝ x y = segment ℝ p q := by
    rcases hDir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact segment_symm ℝ _ _
  have hContact : x ∈ segment ℝ p q ∩ openSegment ℝ e.1 e.2 :=
    ⟨hNew ▸ left_mem_segment ℝ x y,hx⟩
  have hNonpar : ∀ a : ℝ, y-x ≠ a • (e.2-e.1) := by
    rcases hDir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hChain.nonparallel_of_earlier_open_contact e he hContact
    · intro a ha
      apply hChain.nonparallel_of_earlier_open_contact e he hContact (-a)
      rw [neg_smul, ← ha, neg_sub]
  obtain ⟨J⟩ := exists_straightSlitTJunction (hU.sdiff hK) ⟨hxU,hxK⟩
    hEarlier.at_step.distinct hx hNonpar
  have hOrth := hMin.orthogonal_at_earlier_openSegment hU hChain hDir he hx
  have hDistinct : y-x ≠ 0 := by
    rcases hDir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact sub_ne_zero.mpr hChain.at_step.distinct.symm
    · exact sub_ne_zero.mpr hChain.at_step.distinct
  have hNorm : 0 < ⟪y-x,y-x⟫_ℝ := real_inner_self_pos.mpr hDistinct
  have hPositive (z : Plane) (hz : 0 < z.2) : 0 < ⟪y-x,J.chart z-x⟫_ℝ := by
    have hEq : J.chart z - x = z.1 • (e.2-e.1) + z.2 • (y-x) := by
      rw [J.chart_apply]
      abel
    rw [hEq,inner_add_right,real_inner_smul_right,real_inner_smul_right,hOrth,mul_zero,zero_add]
    exact mul_pos hz hNorm
  have hUpper (z : Plane) (hz : z ∈ slitTJunctionBox J.radius) (hz' : 0 < z.2) :
      J.chart z ∈ P := by
    have hzV := J.box_subset (mem_image_of_mem _ hz)
    refine prefixDomain_iff_avoids.mpr ⟨hzV.1,?_⟩
    intro d hd hxD
    by_cases hdX : x ∈ segment ℝ d.1 d.2
    · exact (not_le_of_gt (hPositive z hz'))
        (hMin.earlierSegment_behind_at_endpoint hU hChain hDir hd hdX _ hxD)
    · exact hzV.2 (mem_iUnion₂.mpr
        ⟨d,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd,hdX⟩,hxD⟩)
  have hAxis (z : Plane) (hz : z ∈ slitTJunctionBox J.radius) (hz0 : z.2 = 0) :
      J.chart z ∉ P :=
    fun h ↦ disjoint_left.mp ((planarCrosscutDomain_subset_avoiding U before).2 e he) h
      ((J.old_slit z hz).mpr hz0)
  refine ⟨V,J,sdiff_subset,hUpper,?_,?_,hAxis⟩
  · intro z hz hp'
    change J.chart z ∈ P \ segment ℝ p q ↔ _
    rw [← hNew,Set.mem_sdiff,J.new_slit z hz]
    simp [hUpper z hz hp',hp'.le]
  · intro z hz hz'
    change J.chart z ∈ P \ segment ℝ p q ↔ _
    rw [← hNew,Set.mem_sdiff,J.new_slit z hz]
    refine ⟨And.left,fun h ↦ ⟨h,fun hn ↦ ?_⟩⟩
    exact hAxis z hz (le_antisymm hz' hn.2) h

end LeanGeometry.Ilmanen1995
