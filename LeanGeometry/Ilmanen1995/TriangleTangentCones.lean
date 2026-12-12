module

public import LeanGeometry.Ilmanen1995.TriangleStokes
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Order.Filter.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Tangent sectors at vertices of a finite smooth triangle family -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

/-- The three reference vertices in positive cyclic order. -/
@[expose] public def referenceTriangleCorner (i : Fin 3) : Plane :=
  ![(0,0),(1,0),(0,1)] i

/-- The closed cone at the given reference vertex, given by exactly
those inequalities of the triangle that are active at the vertex. -/
@[expose] public def referenceTriangleCornerCone (i : Fin 3) : Set Plane :=
  if i = 0 then {x | 0 ≤ x.1 ∧ 0 ≤ x.2}
  else if i = 1 then {x | 0 ≤ x.2 ∧ x.1+x.2 ≤ 0}
  else {x | 0 ≤ x.1 ∧ x.1+x.2 ≤ 0}

/-- The strict sector of the same reference corner. -/
@[expose] public def referenceTriangleCornerSector (i : Fin 3) : Set Plane :=
  if i = 0 then {x | 0 < x.1 ∧ 0 < x.2}
  else if i = 1 then {x | 0 < x.2 ∧ x.1+x.2 < 0}
  else {x | 0 < x.1 ∧ x.1+x.2 < 0}

/-- The whole physical triangle lies in the cone translated to
its reference vertex. -/
public theorem sub_referenceTriangleCorner_mem_cone (i : Fin 3) {x : Plane} (hx : x ∈ Δ) :
    x - referenceTriangleCorner i ∈ referenceTriangleCornerCone i := by
  have hx₁ := hx.1.1
  have hx₂ := hx.2.1
  have hs := hx.2.2
  fin_cases i <;> simp [referenceTriangleCornerCone,referenceTriangleCorner] <;>
    constructor <;> linarith


private theorem referenceTriangleCorner_mem (i : Fin 3) : referenceTriangleCorner i ∈ Δ := by
  fin_cases i <;> norm_num [referenceTriangleCorner,standardCoordinateTriangle]

private theorem isClosed_referenceTriangleCornerCone (i : Fin 3) :
    IsClosed (referenceTriangleCornerCone i) := by
  unfold referenceTriangleCornerCone
  split
  · exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)
  · split
    · exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
    · exact (isClosed_le continuous_const continuous_fst).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

private theorem isOpen_referenceTriangleCornerSector (i : Fin 3) :
    IsOpen (referenceTriangleCornerSector i) := by
  unfold referenceTriangleCornerSector
  split
  · exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)
  · split
    · exact (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
    · exact (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)

private theorem smul_mem_referenceTriangleCornerCone {i : Fin 3} {u : Plane}
    (hu : u ∈ referenceTriangleCornerCone i) {t : ℝ} (ht : 0 ≤ t) :
    t • u ∈ referenceTriangleCornerCone i := by
  fin_cases i
  · simp [referenceTriangleCornerCone] at hu ⊢
    exact ⟨mul_nonneg ht hu.1,mul_nonneg ht hu.2⟩
  · simp [referenceTriangleCornerCone] at hu ⊢
    exact ⟨mul_nonneg ht hu.1, by rw [← mul_add]; exact mul_nonpos_of_nonneg_of_nonpos ht hu.2⟩
  · simp [referenceTriangleCornerCone] at hu ⊢
    exact ⟨mul_nonneg ht hu.1, by rw [← mul_add]; exact mul_nonpos_of_nonneg_of_nonpos ht hu.2⟩


private def openTriangle : Set Plane := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1}

private theorem openTriangle_subset_interior : openTriangle ⊆ interior Δ := by
  apply interior_maximal
  · intro z hz
    exact ⟨⟨hz.1.le,by linarith [hz.2.1,hz.2.2]⟩,hz.2.1.le,by linarith [hz.2.2]⟩
  · exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

private theorem interior_of_near_corner_and_scaled_sector (i : Fin 3) :
    ∀ᶠ x in 𝓝 (referenceTriangleCorner i), ∀ t : ℝ, 0 < t →
      t • (x - referenceTriangleCorner i) ∈ referenceTriangleCornerSector i →
        x ∈ interior Δ := by
  fin_cases i
  · have hN : ∀ᶠ x : Plane in 𝓝 (referenceTriangleCorner 0), x.1+x.2 < 1 :=
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).mem_nhds (by
        norm_num [referenceTriangleCorner])
    filter_upwards [hN] with x hx t ht hSector
    have hS : 0 < t*x.1 ∧ 0 < t*x.2 := by
      simpa [referenceTriangleCornerSector,referenceTriangleCorner] using hSector
    exact openTriangle_subset_interior ⟨(mul_pos_iff_of_pos_left ht).mp hS.1,
      (mul_pos_iff_of_pos_left ht).mp hS.2,hx⟩
  · have hN : ∀ᶠ x : Plane in 𝓝 (referenceTriangleCorner 1), 0 < x.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num [referenceTriangleCorner])
    filter_upwards [hN] with x hx t ht hSector
    have hS : 0 < t*x.2 ∧ t*(x.1-1)+t*x.2 < 0 := by
      simpa [referenceTriangleCornerSector,referenceTriangleCorner] using hSector
    have hSum := hS.2
    rw [← mul_add] at hSum
    have hLt := lt_of_not_ge (fun he ↦ (not_lt_of_ge (mul_nonneg ht.le he)) hSum)
    exact openTriangle_subset_interior ⟨hx,(mul_pos_iff_of_pos_left ht).mp hS.1,by linarith⟩
  · have hN : ∀ᶠ x : Plane in 𝓝 (referenceTriangleCorner 2), 0 < x.2 :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds (by norm_num [referenceTriangleCorner])
    filter_upwards [hN] with x hx t ht hSector
    have hS : 0 < t*x.1 ∧ t*x.1+t*(x.2-1) < 0 := by
      simpa [referenceTriangleCornerSector,referenceTriangleCorner] using hSector
    have hSum := hS.2
    rw [← mul_add] at hSum
    have hLt := lt_of_not_ge (fun he ↦ (not_lt_of_ge (mul_nonneg ht.le he)) hSum)
    exact openTriangle_subset_interior ⟨(mul_pos_iff_of_pos_left ht).mp hS.1,hx,by linarith⟩

private theorem vertexRay_tendsto (y u : Plane) :
    Tendsto (fun t : ℝ ↦ y + t • u) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
  have hC : Continuous (fun t : ℝ ↦ y + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : ContinuousWithinAt (fun t : ℝ ↦ y+t • u) (Ioi 0) 0 :=
    hC.continuousAt.continuousWithinAt
  simpa only [ContinuousWithinAt,zero_smul,add_zero] using h0

private theorem inverseVertexRay_slope {F : Plane → Plane} {v : Plane}
    {L : Plane ≃L[ℝ] Plane} (hF : HasStrictFDerivAt F (L : Plane →L[ℝ] Plane) v)
    (u : Plane) :
    let G := hF.localInverse F L v
    Tendsto (fun t : ℝ ↦ t⁻¹ • (G (F v+t • u)-v)) (𝓝[>] (0 : ℝ)) (𝓝 (L.symm u)) := by
  intro G
  have hU : HasDerivAt (fun t : ℝ ↦ F v+t • u) u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (F v))
  have hG : HasFDerivAt G (L.symm : Plane →L[ℝ] Plane) (F v) := hF.to_localInverse.hasFDerivAt
  have h := (hG.comp_hasDerivAt_of_eq (0 : ℝ) hU (by simp)).tendsto_slope_zero_right
  have h0 : G (F v) = v := hF.localInverse_apply_image
  simpa only [Function.comp_apply,zero_add,zero_smul,add_zero,h0,ContinuousLinearEquiv.coe_coe] using h

private theorem eventually_inverse_mem_of_mem_closed_image {F : Plane → Plane} {v : Plane}
    {L : Plane ≃L[ℝ] Plane} (hF : HasStrictFDerivAt F (L : Plane →L[ℝ] Plane) v)
    (hC : ContinuousOn F Δ) (hI : InjOn F Δ) (hv : v ∈ Δ) :
    let G := hF.localInverse F L v
    ∀ᶠ w in 𝓝 (F v), w ∈ F '' Δ → G w ∈ Δ := by
  intro G
  let d := hF.toOpenPartialHomeomorph F
  have hvD : v ∈ d.source := hF.mem_toOpenPartialHomeomorph_source
  have hClosed : IsClosed (F '' (Δ \ d.source)) :=
    (isCompact_standardCoordinateTriangle.diff d.open_source |>.image_of_continuousOn
      (hC.mono sdiff_subset)).isClosed
  have hvClose : F v ∉ F '' (Δ \ d.source) := by
    rintro ⟨x,hx,he⟩
    exact hx.2 (hI hx.1 hv he ▸ hvD)
  filter_upwards [hClosed.isOpen_compl.mem_nhds hvClose] with w hw
  rintro ⟨x,hx,rfl⟩
  have hxD : x ∈ d.source := by
    by_contra h
    exact hw ⟨x,⟨hx,h⟩,rfl⟩
  have he : G (F x) = x := d.left_inv hxD
  rwa [he]

/-- A tangent direction seen frequently in a physical closed face
belongs to its actual derivative image of the reference cone. -/
public theorem mem_triangleCornerCone_of_frequently_mem_image {F : Plane → Plane} (i : Fin 3)
    {L : Plane ≃L[ℝ] Plane}
    (hF : HasStrictFDerivAt F (L : Plane →L[ℝ] Plane) (referenceTriangleCorner i))
    (hC : ContinuousOn F Δ) (hI : InjOn F Δ) {u : Plane}
    (hRay : ∃ᶠ t in 𝓝[>] (0 : ℝ), F (referenceTriangleCorner i)+t • u ∈ F '' Δ) :
    L.symm u ∈ referenceTriangleCornerCone i := by
  let v := referenceTriangleCorner i
  let G := hF.localInverse F L v
  have hRead := (vertexRay_tendsto (F v) u).eventually
    (eventually_inverse_mem_of_mem_closed_image hF hC hI (referenceTriangleCorner_mem i))
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine (isClosed_referenceTriangleCornerCone i).mem_of_frequently_of_tendsto ?_
    (inverseVertexRay_slope hF u)
  exact (hRead.and hPos |>.and_frequently hRay).mono fun t ⟨⟨hB,ht⟩,hA⟩ ↦
    smul_mem_referenceTriangleCornerCone (sub_referenceTriangleCorner_mem_cone i (hB hA))
      (inv_nonneg.mpr ht.le)

/-- A strict tangent direction lies in the image of the open
triangle for every sufficiently small positive step. The inverse at
the actual vertex is used, rather than the tangent approximation
as a substitute for the physical image. -/
public theorem eventually_mem_interior_image_of_mem_triangleCornerSector {F : Plane → Plane}
    (i : Fin 3) {L : Plane ≃L[ℝ] Plane}
    (hF : HasStrictFDerivAt F (L : Plane →L[ℝ] Plane) (referenceTriangleCorner i))
    {u : Plane} (hU : L.symm u ∈ referenceTriangleCornerSector i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F (referenceTriangleCorner i)+t • u ∈ F '' interior Δ := by
  let v := referenceTriangleCorner i
  let G := hF.localInverse F L v
  have hRay := vertexRay_tendsto (F v) u
  have hCont := hF.localInverse_tendsto.comp hRay
  have hSlope := (inverseVertexRay_slope hF u).eventually
    ((isOpen_referenceTriangleCornerSector i).mem_nhds hU)
  have hLocal := hCont.eventually (interior_of_near_corner_and_scaled_sector i)
  have hRight := hRay.eventually hF.eventually_right_inverse
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hSlope,hLocal,hRight,hPos] with t hs hl hr hp
  exact ⟨G (F v+t • u), hl (t⁻¹) (inv_pos.mpr hp) hs, hr⟩

/-- The strict sector is dense in the closed cone, including its
two boundary rays and its origin. -/
public theorem closure_referenceTriangleCornerSector (i : Fin 3) :
    closure (referenceTriangleCornerSector i) = referenceTriangleCornerCone i := by
  apply le_antisymm
  · refine closure_minimal ?_ (isClosed_referenceTriangleCornerCone i)
    intro x hx
    fin_cases i <;>
      simp [referenceTriangleCornerSector,referenceTriangleCornerCone] at hx ⊢ <;>
      exact ⟨hx.1.le,hx.2.le⟩
  · intro x hx
    let c : Plane := (1/3,1/3) - referenceTriangleCorner i
    have hN : Tendsto (fun t : ℝ ↦ x+t • c) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
      vertexRay_tendsto x c
    apply mem_closure_of_tendsto hN
    have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hPos] with t ht
    fin_cases i <;>
      simp [referenceTriangleCornerCone,referenceTriangleCornerSector,referenceTriangleCorner,c] at hx ⊢ <;>
      constructor <;> linarith [hx.1,hx.2]

private theorem exists_tangentFan_of_directional_cover
    {ι : Type*} [Finite ι] (F : ι → Plane → Plane) (y : Plane) (ell : Plane →L[ℝ] ℝ)
    (hC : ∀ i, ContinuousOn (F i) Δ) (hI : ∀ i, InjOn (F i) Δ)
    (hCorner : ∀ i, y ∈ F i '' Δ → ∃ k, F i (referenceTriangleCorner k) = y)
    (hRegular : ∀ i k, F i (referenceTriangleCorner k) = y →
      ContDiffAt ℝ 1 (F i) (referenceTriangleCorner k) ∧
      Injective (fderiv ℝ (F i) (referenceTriangleCorner k)))
    (hDisjoint : Pairwise (fun i j ↦ Disjoint (F i '' interior Δ) (F j '' interior Δ)))
    (hOuter : ∀ u, ell u < 0 →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), y+t • u ∉ ⋃ i, F i '' Δ)
    (hReach : {u | 0 ≤ ell u} ⊆
      closure {u | ∃ᶠ t in 𝓝[>] (0 : ℝ), y+t • u ∈ ⋃ i, F i '' Δ}) :
    let A := {i : ι // y ∈ F i '' Δ}
    ∃ (k : A → Fin 3) (L : A → Plane ≃L[ℝ] Plane),
      (∀ i : A, F i.val (referenceTriangleCorner (k i)) = y ∧
        (L i : Plane →L[ℝ] Plane) = fderiv ℝ (F i.val) (referenceTriangleCorner (k i))) ∧
      (⋃ i : A, (L i).symm ⁻¹' referenceTriangleCornerCone (k i)) = {u | 0 ≤ ell u} ∧
      Pairwise (fun i j : A ↦ Disjoint ((L i).symm ⁻¹' referenceTriangleCornerSector (k i))
        ((L j).symm ⁻¹' referenceTriangleCornerSector (k j))) := by
  classical
  intro A
  choose k hk using fun i : A ↦ hCorner i.val i.property
  let D (i : A) := fderiv ℝ (F i.val) (referenceTriangleCorner (k i))
  let L (i : A) : Plane ≃L[ℝ] Plane :=
    ContinuousLinearEquiv.ofBijective (D i)
      (LinearMap.ker_eq_bot.mpr (hRegular i.val (k i) (hk i)).2)
      (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective
        (f := (D i).toLinearMap)).mp (hRegular i.val (k i) (hk i)).2))
  have hL (i : A) : (L i : Plane →L[ℝ] Plane) = D i := rfl
  have hFD (i : A) :
      HasStrictFDerivAt (F i.val) (L i : Plane →L[ℝ] Plane) (referenceTriangleCorner (k i)) := by
    rw [hL]
    exact (hRegular i.val (k i) (hk i)).1.hasStrictFDerivAt_fderiv one_ne_zero
  have hSmall (i : A) {u : Plane} (hu : (L i).symm u ∈ referenceTriangleCornerSector (k i)) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), y+t • u ∈ F i.val '' interior Δ := by
    simpa only [hk i] using eventually_mem_interior_image_of_mem_triangleCornerSector (k i) (hFD i) hu
  refine ⟨k,L,fun i ↦ ⟨hk i,hL i⟩,Set.Subset.antisymm ?_ ?_,?_⟩
  · intro u hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    have hSet : ∀ v, v ∈ (L i).symm ⁻¹' referenceTriangleCornerSector (k i) → 0 ≤ ell v := by
      intro v hv
      by_contra! hvneg
      obtain ⟨_t,htNear,ht⟩ := ((hOuter v hvneg).and (hSmall i hv)).exists
      exact htNear (mem_iUnion.mpr ⟨i.val,image_mono interior_subset ht⟩)
    have hClosed : IsClosed {v | 0 ≤ ell v} := isClosed_le continuous_const ell.continuous
    have hSubset : (L i).symm ⁻¹' referenceTriangleCornerSector (k i) ⊆ {v | 0 ≤ ell v} := hSet
    have hClosure := closure_minimal hSubset hClosed
    apply hClosure
    have hInvClosure := (L i).symm.toHomeomorph.preimage_closure
      (referenceTriangleCornerSector (k i))
    change u ∈ closure ((L i).symm.toHomeomorph ⁻¹' referenceTriangleCornerSector (k i))
    change (L i).symm u ∈ referenceTriangleCornerCone (k i) at hi
    rw [← hInvClosure,closure_referenceTriangleCornerSector]
    exact hi
  · apply hReach.trans
    apply closure_minimal
    · intro u hu
      rcases frequently_exists.mp (hu.mono fun t ht ↦ mem_iUnion.mp ht) with ⟨j,hJ⟩
      have hj : y ∈ F j '' Δ := ((isCompact_standardCoordinateTriangle.image_of_continuousOn
        (hC j)).isClosed).mem_of_frequently_of_tendsto hJ (vertexRay_tendsto y u)
      let i : A := ⟨j,hj⟩
      refine mem_iUnion.mpr ⟨i,?_⟩
      apply mem_triangleCornerCone_of_frequently_mem_image (k i) (hFD i) (hC j) (hI j)
      simpa only [hk i] using hJ
    · apply isClosed_iUnion_of_finite
      intro i
      exact (isClosed_referenceTriangleCornerCone (k i)).preimage (L i).symm.continuous
  · intro i j hij
    refine Set.disjoint_left.mpr (fun u hi hj ↦ ?_)
    obtain ⟨_t,hti,htj⟩ := ((hSmall i hi).and (hSmall j hj)).exists
    exact (Set.disjoint_left.mp (hDisjoint (fun he ↦ hij (Subtype.ext he)))) hti htj

/-- A chart family with genuine corner incidence and disjoint open
faces gives a complete tangent fan at any local plane or half-plane
point. The cones use the actual derivatives, and their strict
sectors have pairwise disjoint images. Taking `ell = 0` gives the
interior case. -/
public theorem exists_tangentFan_of_finite_triangle_cover
    {ι : Type*} [Finite ι] (F : ι → Plane → Plane) (y : Plane) (ell : Plane →L[ℝ] ℝ)
    (hC : ∀ i, ContinuousOn (F i) Δ) (hI : ∀ i, InjOn (F i) Δ)
    (hCorner : ∀ i, y ∈ F i '' Δ → ∃ k, F i (referenceTriangleCorner k) = y)
    (hRegular : ∀ i k, F i (referenceTriangleCorner k) = y →
      ContDiffAt ℝ 1 (F i) (referenceTriangleCorner k) ∧
      Injective (fderiv ℝ (F i) (referenceTriangleCorner k)))
    (hDisjoint : Pairwise (fun i j ↦ Disjoint (F i '' interior Δ) (F j '' interior Δ)))
    (hNeighborhood : ∀ᶠ w in 𝓝 y, (w ∈ ⋃ i, F i '' Δ) ↔ 0 ≤ ell (w-y)) :
    let A := {i : ι // y ∈ F i '' Δ}
    ∃ (k : A → Fin 3) (L : A → Plane ≃L[ℝ] Plane),
      (∀ i : A, F i.val (referenceTriangleCorner (k i)) = y ∧
        (L i : Plane →L[ℝ] Plane) = fderiv ℝ (F i.val) (referenceTriangleCorner (k i))) ∧
      (⋃ i : A, (L i).symm ⁻¹' referenceTriangleCornerCone (k i)) = {u | 0 ≤ ell u} ∧
      Pairwise (fun i j : A ↦ Disjoint ((L i).symm ⁻¹' referenceTriangleCornerSector (k i))
        ((L j).symm ⁻¹' referenceTriangleCornerSector (k j))) := by
  have hNear (u : Plane) : ∀ᶠ t in 𝓝[>] (0 : ℝ), (y+t • u ∈ ⋃ i, F i '' Δ) ↔ 0 ≤ ell u := by
    filter_upwards [(vertexRay_tendsto y u).eventually hNeighborhood,self_mem_nhdsWithin]
      with t ht hp
    have he : ell (y+t • u-y) = t*ell u := by
      rw [add_sub_cancel_left,map_smul,smul_eq_mul]
    rw [ht,he,mul_nonneg_iff_of_pos_left hp]
  refine exists_tangentFan_of_directional_cover F y ell hC hI hCorner hRegular hDisjoint
    (fun u hu ↦ (hNear u).mono fun _ ht ↦ fun h ↦ hu.not_ge (ht.mp h)) ?_
  intro u hu
  exact subset_closure ((hNear u).mono (fun _ ht ↦ ht.mpr hu)).frequently

/-- If a finite face family fills one side of a genuine smooth defining
function at its boundary, its tangent cones fill the half-plane of
the defining differential. Tangent rays are included by closure,
without assuming that a straight tangent ray lies in the curved region. -/
public theorem exists_tangentFan_of_smooth_boundary_cover
    {ι : Type*} [Finite ι] (F : ι → Plane → Plane) (y : Plane) (g : Plane → ℝ) (ell : Plane →L[ℝ] ℝ) (hG : HasFDerivAt g ell y)
    (hZero : g y = 0) (hEll : ell ≠ 0)
    (hC : ∀ i, ContinuousOn (F i) Δ) (hI : ∀ i, InjOn (F i) Δ)
    (hCorner : ∀ i, y ∈ F i '' Δ → ∃ k, F i (referenceTriangleCorner k) = y)
    (hRegular : ∀ i k, F i (referenceTriangleCorner k) = y →
      ContDiffAt ℝ 1 (F i) (referenceTriangleCorner k) ∧
      Injective (fderiv ℝ (F i) (referenceTriangleCorner k)))
    (hDisjoint : Pairwise (fun i j ↦ Disjoint (F i '' interior Δ) (F j '' interior Δ)))
    (hNeighborhood : ∀ᶠ w in 𝓝 y, (w ∈ ⋃ i, F i '' Δ) ↔ 0 ≤ g w) :
    let A := {i : ι // y ∈ F i '' Δ}
    ∃ (k : A → Fin 3) (L : A → Plane ≃L[ℝ] Plane),
      (∀ i : A, F i.val (referenceTriangleCorner (k i)) = y ∧
        (L i : Plane →L[ℝ] Plane) = fderiv ℝ (F i.val) (referenceTriangleCorner (k i))) ∧
      (⋃ i : A, (L i).symm ⁻¹' referenceTriangleCornerCone (k i)) = {u | 0 ≤ ell u} ∧
      Pairwise (fun i j : A ↦ Disjoint ((L i).symm ⁻¹' referenceTriangleCornerSector (k i))
        ((L j).symm ⁻¹' referenceTriangleCornerSector (k j))) := by
  have hDer (u : Plane) : HasDerivAt (fun t : ℝ ↦ g (y+t • u)) (ell u) 0 := by
    have hL : HasDerivAt (fun t : ℝ ↦ y+t • u) u 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have hg : HasFDerivAt g ell (y+(0 : ℝ) • u) := by simpa only [zero_smul,add_zero] using hG
    exact hg.comp_hasDerivAt 0 hL
  have hVal (u : Plane) : g (y+(0 : ℝ) • u) = 0 := by
    simpa only [zero_smul,add_zero] using hZero
  have hIn (u : Plane) (hu : 0 < ell u) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), y+t • u ∈ ⋃ i, F i '' Δ := by
    have hd : 0 < deriv (fun t : ℝ ↦ g (y+t • u)) 0 := (hDer u).deriv.symm ▸ hu
    filter_upwards [(vertexRay_tendsto y u).eventually hNeighborhood,
      (eventually_nhdsWithin_sign_eq_of_deriv_pos hd (hVal u)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0), self_mem_nhdsWithin]
      with t hN hSign ht
    have ht' : 0 < t := ht
    rw [sub_zero,sign_pos ht'] at hSign
    exact hN.mpr (sign_eq_one_iff.mp hSign).le
  have hOut (u : Plane) (hu : ell u < 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), y+t • u ∉ ⋃ i, F i '' Δ := by
    have hd : deriv (fun t : ℝ ↦ g (y+t • u)) 0 < 0 := (hDer u).deriv.symm ▸ hu
    filter_upwards [(vertexRay_tendsto y u).eventually hNeighborhood,
      (eventually_nhdsWithin_sign_eq_of_deriv_neg hd (hVal u)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0), self_mem_nhdsWithin]
      with t hN hSign ht
    have ht' : 0 < t := ht
    rw [zero_sub,sign_neg (neg_neg_of_pos ht')] at hSign
    exact fun h ↦ (sign_eq_neg_one_iff.mp hSign).not_ge (hN.mp h)
  refine exists_tangentFan_of_directional_cover F y ell hC hI hCorner hRegular hDisjoint hOut ?_
  intro u hu
  have hu' : 0 ≤ ell u := hu
  have hW : ∃ w, 0 < ell w := by
    by_contra! hh
    apply hEll
    apply ContinuousLinearMap.ext
    intro w
    have h₁ := hh w
    have h₂ := hh (-w)
    rw [map_neg] at h₂
    change ell w = 0
    linarith
  obtain ⟨w,hw⟩ := hW
  apply mem_closure_of_tendsto (vertexRay_tendsto u w)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have ht' : 0 < t := ht
  refine (hIn _ ?_).frequently
  rw [map_add,map_smul,smul_eq_mul]
  exact add_pos_of_nonneg_of_pos hu' (mul_pos ht' hw)

end LeanGeometry.Ilmanen1995
