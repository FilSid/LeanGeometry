module

public import LeanGeometry.Ilmanen1995.UnorientedSharedEdgeCancellation
import all LeanGeometry.Ilmanen1995.UnorientedSharedEdgeCancellation -- the reference inward direction
import Mathlib.Tactic.Linarith

/-! # Actual inward rays at a paired open edge of immersed triangles -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "J°" => Ioo (0 : ℝ) 1

/-- A strictly inward tangent ray at an open reference side is a ray in
the actual open image of the triangle near the given parameter. The local
inverse sends the nearby physical points into any retained neighborhood
of the original parameter. -/
public theorem eventually_mem_interior_image_of_openEdge_inward_ray
    {F : Plane → Plane} (i : Fin 3) {s : ℝ} (hs : s ∈ J°) {A : Plane ≃L[ℝ] Plane}
    (hF : HasStrictFDerivAt F (A : Plane →L[ℝ] Plane) (coordinateTriangleEdge i s))
    {W : Set Plane} (hW : W ∈ 𝓝 (coordinateTriangleEdge i s))
    {u : Plane} (hU : 0 < planarEdgeCross (coordinateTriangleEdgeVelocity i) (A.symm u)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      F (coordinateTriangleEdge i s)+t•u ∈ F '' (interior Δ ∩ W) := by
  let z := coordinateTriangleEdge i s
  let G := hF.localInverse F A z
  let ray (t : ℝ) := F z+t•u
  have hRayD : HasDerivAt ray u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (F z))
  have hRay0 : ray 0 = F z := by simp [ray]
  have hGD : HasFDerivAt G (A.symm : Plane →L[ℝ] Plane) (F z) :=
    hF.to_localInverse.hasFDerivAt
  have hD := hGD.comp_hasDerivAt_of_eq (0 : ℝ) hRayD hRay0.symm
  have hG0 : (G ∘ ray) 0 = z := by
    change G (ray 0) = z
    rw [hRay0]
    exact hF.localInverse_apply_image
  have hInt := eventually_mem_triangle_interior_of_inward_edge_derivative i hs hD hG0 hU
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), (G ∘ ray) t ∈ W :=
    (hD.continuousAt.eventually (hG0.symm ▸ hW)).filter_mono nhdsWithin_le_nhds
  have hInv : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (G (ray t)) = ray t :=
    (hRayD.continuousAt.eventually (hRay0.symm ▸ hF.eventually_right_inverse)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hInt,hNear,hInv] with t ht htW htInv
  exact ⟨G (ray t),⟨ht,htW⟩,htInv⟩

/-- The actual inward covector, expressed in the physical plane by the
inverse derivative of the face chart. -/
@[expose] public def triangleEdgeInwardCovector
    (i : Fin 3) (A : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] ℝ :=
  ((coordinateTriangleEdgeVelocity i).1 • ContinuousLinearMap.snd ℝ ℝ ℝ -
    (coordinateTriangleEdgeVelocity i).2 • ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    A.symm.toContinuousLinearMap

/-- Coordinate readout of the transverse covector in the true derivative
coordinates. -/
public theorem triangleEdgeInwardCovector_apply
    (i : Fin 3) (A : Plane ≃L[ℝ] Plane) (u : Plane) :
    triangleEdgeInwardCovector i A u = planarEdgeCross (coordinateTriangleEdgeVelocity i) (A.symm u) :=
  rfl

/-- Each open edge has a strict inward direction. The same explicit
reference segment points toward the barycenter of the closed face. -/
public theorem triangleEdgeInwardCovector_exists_positive
    (i : Fin 3) (A : Plane ≃L[ℝ] Plane) (s : ℝ) :
    ∃ u : Plane, 0 < triangleEdgeInwardCovector i A u := by
  refine ⟨A (((1/3,1/3) : Plane)-coordinateTriangleEdge i s),?_⟩
  rw [triangleEdgeInwardCovector_apply,A.symm_apply_apply,inward_center_cross]
  norm_num

private theorem strict_neg_of_disjoint_positive_halfplanes
    {l k : Plane →L[ℝ] ℝ} (hk : ∃ u, 0 < k u)
    (hDis : ∀ u, 0 < l u → ¬ 0 < k u) {x : Plane} (hx : 0 < l x) : k x < 0 := by
  refine lt_of_le_of_ne (le_of_not_gt (hDis x hx)) ?_
  intro hzero
  obtain ⟨w,hw⟩ := hk
  let p (t : ℝ) := x+t•w
  have hCont : Continuous (l ∘ p) :=
    l.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hRead : (l ∘ p) 0 = l x := by simp [p]
  have hL : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (l ∘ p) t :=
    (hCont.continuousAt.eventually (Ioi_mem_nhds (hRead.symm ▸ hx))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,htPos⟩ := (hL.and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have htPos' : 0 < t := htPos
  apply hDis (p t) ht
  change 0 < k (x+t•w)
  rw [map_add,map_smul,hzero,zero_add,smul_eq_mul]
  exact mul_pos htPos' hw

/-- Two nonempty disjoint strict linear halfplanes have opposite signs
at every direction off their shared boundary line. -/
public theorem opposite_sign_of_disjoint_positive_halfplanes
    {l k : Plane →L[ℝ] ℝ} (hl : ∃ w, 0 < l w) (hk : ∃ w, 0 < k w)
    (hDis : ∀ w, 0 < l w → ¬ 0 < k w) (u : Plane) :
    (0 < l u ↔ k u < 0) ∧ (l u < 0 ↔ 0 < k u) := by
  have hDis' (w : Plane) (hw : 0 < k w) : ¬ 0 < l w := fun hw' ↦ hDis w hw' hw
  have h₁ : 0 < l u → k u < 0 := strict_neg_of_disjoint_positive_halfplanes hk hDis
  have h₂ : 0 < k u → l u < 0 := strict_neg_of_disjoint_positive_halfplanes hl hDis'
  refine ⟨⟨h₁,?_⟩,⟨?_,h₂⟩⟩
  · intro h
    have hn : 0 < k (-u) := by simpa only [map_neg] using neg_pos.mpr h
    have h' := strict_neg_of_disjoint_positive_halfplanes hl hDis' hn
    simpa only [map_neg,neg_lt_zero] using h'
  · intro h
    have hn : 0 < l (-u) := by simpa only [map_neg] using neg_pos.mpr h
    have h' := strict_neg_of_disjoint_positive_halfplanes hk hDis hn
    simpa only [map_neg,neg_lt_zero] using h'

/-- A nonempty strict inward halfplane contained in the nonnegative side
of a nonzero score derivative owns exactly the strict inward directions
of that score. The nonnegative premise is enough to identify the open
halfplane. -/
public theorem same_sign_of_nonneg_on_positive_halfplane
    {l k : Plane →L[ℝ] ℝ} (hl : ∃ w, 0 < l w) (hk : ∃ w, 0 < k w)
    (h : ∀ w, 0 < l w → 0 ≤ k w) (u : Plane) :
    0 < l u ↔ 0 < k u := by
  obtain ⟨w,hw⟩ := hk
  have hNeg : ∃ v, 0 < (-k) v := ⟨-w,by simpa only [neg_apply,map_neg,neg_neg] using hw⟩
  have hDis (v : Plane) (hv : 0 < l v) : ¬ 0 < (-k) v :=
    not_lt_of_ge (neg_nonpos.mpr (h v hv))
  simpa only [neg_apply,neg_lt_zero] using
    (opposite_sign_of_disjoint_positive_halfplanes hl hNeg hDis u).1

/-- At a common physical point of two open sides, the strict inward rays
of disjoint actual triangle interiors are opposite. The conclusion uses
the two true local inverse charts with their retained reference
neighborhoods. No matching tangent ratio or choice of orientation is
needed. -/
public theorem paired_openEdge_raySides_of_disjoint_interiors
    {F G : Plane → Plane} (i j : Fin 3) {s t : ℝ} (hs : s ∈ J°) (ht : t ∈ J°)
    {A B : Plane ≃L[ℝ] Plane}
    (hF : HasStrictFDerivAt F (A : Plane →L[ℝ] Plane) (coordinateTriangleEdge i s))
    (hG : HasStrictFDerivAt G (B : Plane →L[ℝ] Plane) (coordinateTriangleEdge j t))
    (hPoint : F (coordinateTriangleEdge i s) = G (coordinateTriangleEdge j t))
    {U V : Set Plane} (hU : U ∈ 𝓝 (coordinateTriangleEdge i s)) (hV : V ∈ 𝓝 (coordinateTriangleEdge j t))
    (hDis : Disjoint (F '' (interior Δ ∩ U)) (G '' (interior Δ ∩ V))) :
    let l := triangleEdgeInwardCovector i A
    let k := triangleEdgeInwardCovector j B
    let x := F (coordinateTriangleEdge i s)
    (∀ u, (0 < l u ↔ k u < 0) ∧ (l u < 0 ↔ 0 < k u)) ∧
    (∀ u, 0 < l u → ∀ᶠ ε in 𝓝[>] (0 : ℝ), x+ε•u ∈ F '' (interior Δ ∩ U)) ∧
    (∀ u, l u < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), x+ε•u ∈ G '' (interior Δ ∩ V)) := by
  intro l k x
  have hFirst (u : Plane) (hu : 0 < l u) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), x+ε•u ∈ F '' (interior Δ ∩ U) :=
    eventually_mem_interior_image_of_openEdge_inward_ray i hs hF hU hu
  have hSecond (u : Plane) (hu : 0 < k u) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), x+ε•u ∈ G '' (interior Δ ∩ V) := by
    have h := eventually_mem_interior_image_of_openEdge_inward_ray j ht hG hV hu
    change ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (coordinateTriangleEdge i s)+ε•u ∈ _
    rw [hPoint]
    exact h
  have hDis' (u : Plane) (hu : 0 < l u) (hv : 0 < k u) : False := by
    obtain ⟨ε,hε₁,hε₂⟩ := ((hFirst u hu).and (hSecond u hv)).exists
    exact Set.disjoint_left.mp hDis hε₁ hε₂
  have hSign := opposite_sign_of_disjoint_positive_halfplanes
    (triangleEdgeInwardCovector_exists_positive i A s) (triangleEdgeInwardCovector_exists_positive j B t) hDis'
  exact ⟨hSign,hFirst,fun u hu ↦ hSecond u ((hSign u).2.mp hu)⟩

end LeanGeometry.Ilmanen1995
