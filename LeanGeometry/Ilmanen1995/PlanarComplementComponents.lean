module

public import LeanGeometry.Ilmanen1995.PlanarCrosscutIteration
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The closed complementary components of a bounded planar domain -/

namespace LeanGeometry.Ilmanen1995

open Set Function Metric

private theorem isConnected_complex_exterior_closedBall {R : ℝ} (hR : 0 ≤ R) :
    IsConnected ((closedBall (0 : ℂ) R)ᶜ) := by
  let f (z : ℂ × ℝ) : ℂ := z.2 • z.1
  have hImg : f '' (sphere (0 : ℂ) 1 ×ˢ Ioi R) = (closedBall (0 : ℂ) R)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨w,t⟩,⟨hw,ht⟩,rfl⟩
      have hw' : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hw
      change ¬dist (t • w) 0 ≤ R
      rw [not_le,dist_zero_right,norm_smul,Real.norm_of_nonneg (hR.trans ht.le),hw',mul_one]
      exact ht
    · intro hz
      have hz' : R < ‖z‖ := by simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hz
      have hp := hR.trans_lt hz'
      refine ⟨(‖z‖⁻¹ • z,‖z‖), ⟨?_,hz'⟩,?_⟩
      · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
          inv_mul_cancel₀ hp.ne']
      · change ‖z‖ • (‖z‖⁻¹ • z) = z
        rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [← hImg]
  have hRank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  exact ((isConnected_sphere hRank 0 zero_le_one).prod isConnected_Ioi).image f
    (continuous_snd.smul continuous_fst).continuousOn

private theorem closed_componentIn {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) {x : X} (hx : x ∈ S) : IsClosed (connectedComponentIn S x) := by
  rw [connectedComponentIn_eq_image hx]
  exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

/-- A bounded open planar region has a distinguished complementary
component that contains the exterior of a disk. Every other closed
complementary component is compact. -/
public theorem exists_compact_holes_of_bounded_planar_domain {U : Set ℂ}
    (hU : IsOpen U) (hBound : Bornology.IsBounded U) :
    ∃ z ∈ Uᶜ, ∃ R : ℝ, 0 ≤ R ∧ (closedBall (0 : ℂ) R)ᶜ ⊆ connectedComponentIn Uᶜ z ∧
      ∀ x ∈ Uᶜ, x ∉ connectedComponentIn Uᶜ z →
        IsCompact (connectedComponentIn Uᶜ x) := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).mp hBound
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hBall : U ⊆ closedBall (0 : ℂ) R := hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  let E := (closedBall (0 : ℂ) R)ᶜ
  have hEU : E ⊆ Uᶜ := compl_subset_compl.mpr hBall
  have hE : IsConnected E := isConnected_complex_exterior_closedBall hR
  obtain ⟨z,hz⟩ := hE.nonempty
  have hSub := hE.isPreconnected.subset_connectedComponentIn hz hEU
  refine ⟨z,hEU hz,R,hR,hSub,?_⟩
  intro x hx hxNot
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    (closed_componentIn hU.isClosed_compl hx) ?_
  intro y hy
  by_contra hy'
  have hyz := hSub (show y ∈ E from hy')
  have hEq := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyz).symm
  exact hxNot (hEq ▸ mem_connectedComponentIn hx)

private theorem class_member_of_componentIn {X : Type*} [TopologicalSpace X] {S : Set X}
    (w z : S) (h : w.val ∈ connectedComponentIn S z.val) :
    ConnectedComponents.mk w = ConnectedComponents.mk z := by
  rw [connectedComponentIn_eq_image z.property] at h
  obtain ⟨v,hv,heq⟩ := h
  exact ConnectedComponents.coe_eq_coe'.mpr (Subtype.ext heq ▸ hv)

private theorem mem_componentIn_of_class {X : Type*} [TopologicalSpace X] {S : Set X}
    (w z : S) (h : ConnectedComponents.mk w = ConnectedComponents.mk z) :
    w.val ∈ connectedComponentIn S z.val := by
  rw [connectedComponentIn_eq_image z.property]
  exact mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.mp h)

/-- A bounded connected open planar domain with finitely many actual
closed complementary components admits the complete finite sequence
of proper crosscuts. The count is the number of original complement
components minus one, and the exact component count holds at every
prefix. -/
public theorem exists_planarCrosscutChain_of_finite_bounded_domain
    {U : Set ℂ} [Finite (ConnectedComponents ↥Uᶜ)]
    (hU : IsOpen U) (hConn : IsConnected U) (hBound : Bornology.IsBounded U) :
    ∃ cuts : List (ℂ × ℂ), cuts.length = Nat.card (ConnectedComponents ↥Uᶜ) - 1 ∧
      ProperPlanarCrosscutChain U cuts ∧ IsConnected (planarCrosscutDomain U cuts)ᶜ ∧
      ∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) + before.length =
            Nat.card (ConnectedComponents ↥Uᶜ) := by
  classical
  let I := ConnectedComponents ↥Uᶜ
  choose rep hRep using (ConnectedComponents.surjective_coe (α := ↥Uᶜ))
  let K (i : I) := connectedComponentIn Uᶜ (rep i).val
  have hK (i : I) : IsClosed (K i) := closed_componentIn hU.isClosed_compl (rep i).property
  have hConnK (i : I) : IsConnected (K i) := isConnected_connectedComponentIn_iff.mpr (rep i).property
  have hDis : Pairwise (fun i j ↦ Disjoint (K i) (K j)) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    intro z hzI hzJ
    let w : (Uᶜ : Set ℂ) := ⟨z,connectedComponentIn_subset _ _ hzI⟩
    have hi := class_member_of_componentIn w (rep i) hzI
    have hj := class_member_of_componentIn w (rep j) hzJ
    rw [hRep] at hi hj
    exact hij (hi.symm.trans hj)
  have hCover : (⋃ i, K i) = Uᶜ := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact connectedComponentIn_subset _ _ hi
    · intro hz
      let w : (Uᶜ : Set ℂ) := ⟨z,hz⟩
      let i : I := ConnectedComponents.mk w
      exact mem_iUnion.mpr ⟨i,mem_componentIn_of_class w (rep i) (hRep i).symm⟩
  obtain ⟨z,hz,R,hR,hE,hComp⟩ := exists_compact_holes_of_bounded_planar_domain hU hBound
  let exterior : I := ConnectedComponents.mk ⟨z,hz⟩
  have hCompact (i : I) (hi : i ≠ exterior) : IsCompact (K i) := by
    apply hComp (rep i).val (rep i).property
    intro hx
    have heq := class_member_of_componentIn (rep i) ⟨z,hz⟩ hx
    rw [hRep] at heq
    exact hi heq
  have hUeq : (⋃ i, K i)ᶜ = U := by rw [hCover,compl_compl]
  obtain ⟨cuts,hLen,hChain,hFinal,hCount⟩ :=
    exists_planarCrosscutChain_to_connected_complement K hK hConnK hDis exterior hCompact
      (hUeq.symm ▸ hConn)
  rw [hUeq] at hChain hFinal hCount
  exact ⟨cuts,hLen,hChain,hFinal,hCount⟩

/-- Every closed complementary component of a nonempty open planar
domain meets its actual frontier. A minimizing segment to the closure of
the domain supplies a connected subset of the complement reaching it. -/
public theorem planar_complement_component_meets_frontier {U : Set ℂ}
    (hU : IsOpen U) (hUn : U.Nonempty) {x : ℂ} (hx : x ∈ Uᶜ) :
    (frontier U ∩ connectedComponentIn Uᶜ x).Nonempty := by
  by_cases hxC : x ∈ closure U
  · exact ⟨x,⟨hxC,fun h ↦ hx (interior_subset h)⟩,mem_connectedComponentIn hx⟩
  obtain ⟨y,hy,hInf⟩ := isClosed_closure.exists_infDist_eq_dist hUn.closure x
  have hxy : x ≠ y := fun h ↦ hxC (h.symm ▸ hy)
  have hOpen : openSegment ℝ x y ⊆ Uᶜ := by
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩ hz
    have hFar : dist x y ≤ dist x (AffineMap.lineMap x y t) :=
      hInf ▸ infDist_le_dist_of_mem (subset_closure hz)
    rw [dist_left_lineMap, Real.norm_eq_abs,abs_of_pos ht.1] at hFar
    exact ((mul_lt_mul_of_pos_right ht.2 (dist_pos.mpr hxy)).trans_eq (one_mul _)).not_ge hFar
  have hSeg : segment ℝ x y ⊆ Uᶜ := by
    rw [← closure_openSegment]
    exact closure_minimal hOpen hU.isClosed_compl
  have hyS : y ∈ Uᶜ := hSeg (right_mem_segment ℝ x y)
  exact ⟨y,⟨hy,fun h ↦ hyS (interior_subset h)⟩,
    (convex_segment (𝕜 := ℝ) x y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ x y) hSeg (right_mem_segment ℝ x y)⟩

/-- A finite cover of the actual frontier by connected subsets of the
closed complement proves finiteness of its closed complementary
components. This applies to closed material edges and vertex singletons. -/
public theorem finite_planar_complement_components_of_frontier_cover
    {ι : Type*} [Finite ι] {U : Set ℂ} (hU : IsOpen U) (hUn : U.Nonempty)
    (P : ι → Set ℂ) (hPre : ∀ i, IsPreconnected (P i)) (hSub : ∀ i, P i ⊆ Uᶜ)
    (hFront : frontier U ⊆ ⋃ i, P i) :
    Finite (ConnectedComponents ↥Uᶜ) := by
  classical
  let I := {i : ι // (P i).Nonempty}
  choose p hp using fun i : I ↦ i.property
  let point (i : I) : (Uᶜ : Set ℂ) := ⟨p i,hSub i.val (hp i)⟩
  let label (i : I) := ConnectedComponents.mk (point i)
  refine Finite.of_surjective label ?_
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y,hyFront,hyComp⟩ := planar_complement_component_meets_frontier hU hUn x.property
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hFront hyFront)
  let j : I := ⟨i,⟨y,hi⟩⟩
  let z : (Uᶜ : Set ℂ) := ⟨y,hSub i hi⟩
  have hY : z.val ∈ connectedComponentIn Uᶜ (point j).val :=
    (hPre i).subset_connectedComponentIn (hp j) (hSub i) hi
  exact ⟨j,(class_member_of_componentIn z (point j) hY).symm.trans
    (class_member_of_componentIn z x hyComp)⟩

/-- A bounded chart domain with a finite connected-piece frontier cover
admits the proper crosscut sequence without assuming a component count
or a decomposition of its complement as input. -/
public theorem exists_planarCrosscutChain_of_finite_frontier_cover
    {ι : Type*} [Finite ι] {U : Set ℂ}
    (hU : IsOpen U) (hConn : IsConnected U) (hBound : Bornology.IsBounded U)
    (P : ι → Set ℂ) (hPre : ∀ i, IsPreconnected (P i)) (hSub : ∀ i, P i ⊆ Uᶜ)
    (hFront : frontier U ⊆ ⋃ i, P i) :
    ∃ cuts : List (ℂ × ℂ), cuts.length = Nat.card (ConnectedComponents ↥Uᶜ) - 1 ∧
      ProperPlanarCrosscutChain U cuts ∧ IsConnected (planarCrosscutDomain U cuts)ᶜ ∧
      ∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain U before)ᶜ) + before.length =
            Nat.card (ConnectedComponents ↥Uᶜ) := by
  let : Finite (ConnectedComponents ↥Uᶜ) :=
    finite_planar_complement_components_of_frontier_cover hU hConn.nonempty P hPre hSub hFront
  exact exists_planarCrosscutChain_of_finite_bounded_domain hU hConn hBound

/-- A bounded open region surrounded by a frontier in a bounded chart
domain with connected complement is contained in that domain. In
particular a separately established polygonal interior fills inside the
cut domain whenever its boundary lies there. -/
public theorem bounded_open_subset_of_frontier_subset_connected_complement
    {U V : Set ℂ} (hUb : Bornology.IsBounded U) (hConn : IsConnected Uᶜ)
    (hVo : IsOpen V) (hVb : Bornology.IsBounded V) (hFront : frontier V ⊆ U) :
    V ⊆ U := by
  have hCover : Uᶜ ⊆ V ∪ (closure V)ᶜ := by
    intro z hz
    by_cases hzC : z ∈ closure V
    · refine Or.inl ?_
      by_contra! hn
      exact hz (hFront ⟨hzC,fun h ↦ hn (interior_subset h)⟩)
    · exact Or.inr hzC
  have hDis : Disjoint V (closure V)ᶜ :=
    disjoint_left.mpr fun _ hz hzc ↦ hzc (subset_closure hz)
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).mp (hUb.union hVb.closure)
  let a : ℝ := max r 0 + 1
  let z : ℂ := a
  have ha : 0 ≤ a := by dsimp [a]; have := le_max_right r 0; linarith
  have hzFar : z ∉ closedBall (0 : ℂ) r := by
    rw [mem_closedBall,dist_zero_right]
    change ¬‖(a : ℂ)‖ ≤ r
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    dsimp [a]
    have := le_max_left r 0
    linarith
  have hzU : z ∈ Uᶜ := fun hz ↦ hzFar (hr (Or.inl hz))
  have hzV : z ∈ (closure V)ᶜ := fun hz ↦ hzFar (hr (Or.inr hz))
  rcases hConn.isPreconnected.subset_or_subset hVo isClosed_closure.isOpen_compl hDis hCover with h | h
  · exact (hzV (subset_closure (h hzU))).elim
  · intro x hx
    by_contra! hn
    exact h hn (subset_closure hx)

end LeanGeometry.Ilmanen1995
