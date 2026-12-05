module

public import LeanGeometry.Ilmanen1995.TriangleTangentCones
public import LeanGeometry.Ilmanen1995.OrientedPlanarMesh
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases

/-! # The actual tangent fan of a native planar mesh -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Geometry Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

private theorem planarMeshTriangle_at_referenceCorner (v : Fin 3 → Plane) (i : Fin 3) :
    planarMeshTriangle v (referenceTriangleCorner i) = v i := by
  fin_cases i <;> simp [planarMeshTriangle_apply,referenceTriangleCorner]

private theorem planarMeshTriangleLinear_injective (v : Fin 3 → Plane)
    (h : 0 < planarEdgeCross (v 1-v 0) (v 2-v 0)) : Injective (planarMeshTriangleLinear v) := by
  let D := planarMeshTriangleLinear v
  have hDer : HasFDerivAt (planarMeshTriangle v) D 0 :=
    D.hasFDerivAt.const_add (v 0)
  have hDet := basis_det_fderiv_planarMeshTriangle v 0
  rw [hDer.fderiv] at hDet
  have hEq : (![D (1,0), D (0,1)] : Fin 2 → Plane) =
      D.toLinearMap ∘ (Module.Basis.finTwoProd ℝ) := by
    funext i
    fin_cases i <;> simp
  rw [hEq,Module.Basis.det_comp,Module.Basis.det_self,mul_one] at hDet
  have hNZ : D.toLinearMap.det ≠ 0 := (hDet.symm ▸ h).ne'
  exact LinearMap.ker_eq_bot.mp (by
    by_contra hKer
    exact hNZ (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hKer))

private noncomputable def planarMeshTriangleHomeomorph (v : Fin 3 → Plane)
    (h : 0 < planarEdgeCross (v 1-v 0) (v 2-v 0)) : Plane ≃ₜ Plane :=
  let L := planarMeshTriangleLinear v
  let e := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr (planarMeshTriangleLinear_injective v h))
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (planarMeshTriangleLinear_injective v h)))
  e.toHomeomorph.trans (Homeomorph.addLeft (v 0))

private theorem planarMeshTriangleHomeomorph_apply (v : Fin 3 → Plane)
    (h : 0 < planarEdgeCross (v 1-v 0) (v 2-v 0)) (z : Plane) :
    planarMeshTriangleHomeomorph v h z = planarMeshTriangle v z := by rfl

/-- Distinct two-dimensional native mesh faces have disjoint ambient
interiors. A common subface has at most two vertices and cannot
contain any open subset of the plane. -/
public theorem disjoint_interior_planarMesh_faces
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {s t : Finset Plane}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hs₃ : s.card = 3) (ht₃ : t.card = 3)
    (hne : s ≠ t) :
    Disjoint (interior (convexHull ℝ (s : Set Plane))) (interior (convexHull ℝ (t : Set Plane))) := by
  refine Set.disjoint_left.mpr (fun z hzS hzT ↦ ?_)
  have hS : s ∩ t ⊂ s := by
    refine lt_of_le_of_ne Finset.inter_subset_left (fun he ↦ ?_)
    have hST := Finset.inter_eq_left.mp he
    exact hne (Finset.eq_of_subset_of_card_le hST (ht₃.trans hs₃.symm).le)
  have hCard : ((s ∩ t : Finset Plane) : Set Plane).encard ≤ Module.finrank ℝ Plane := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    have h := Finset.card_lt_card hS
    have hDim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
    rw [hDim]
    exact_mod_cast (by omega : (s ∩ t).card ≤ 2)
  have hAffine : affineSpan ℝ ((s ∩ t : Finset Plane) : Set Plane) ≠ ⊤ := by
    simpa only [id_eq,image_id'] using
      affineSpan_image_ne_top_of_encard_le_finrank ℝ (s ∩ t).finite_toSet hCard (id : Plane → Plane)
  have hMeet := K.convexHull_inter_convexHull hs ht
  rw [← Finset.coe_inter] at hMeet
  have hz : z ∈ interior (convexHull ℝ ((s ∩ t : Finset Plane) : Set Plane)) := by
    rw [← hMeet,interior_inter]
    exact ⟨hzS,hzT⟩
  exact hAffine (affineSpan_eq_top_of_nonempty_interior ⟨z,hz⟩)

/-- At a genuine native mesh vertex, the incident positively ordered
triangle faces alone give the exact tangent fan of the mesh. All
incidence, local regularity and disjointness hypotheses of the
smooth fan theorem follow from the simplicial-complex data. The local
half-plane condition is on the actual carrier; `ell = 0` describes
a vertex in its interior. -/
public theorem exists_tangentFan_at_planarMesh_vertex
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] (hFinite : K.faces.Finite)
    (hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (y : Plane) (hy : y ∈ K.vertices) (ell : Plane →L[ℝ] ℝ)
    (hNeighborhood : ∀ᶠ w in 𝓝 y, w ∈ K.space ↔ 0 ≤ ell (w-y)) :
    let T := {s : Finset Plane // s ∈ K.faces ∧ s.card = 3}
    let A := {s : T // y ∈ s.val}
    ∃ (v : ∀ s : T, Fin 3 ≃ s.val) (k : A → Fin 3) (L : A → Plane ≃L[ℝ] Plane),
      (∀ s : T, 0 < planarEdgeCross ((v s 1).val-(v s 0).val) ((v s 2).val-(v s 0).val)) ∧
      (∀ i : A, (v i.val (k i)).val = y ∧
        (L i : Plane →L[ℝ] Plane) = planarMeshTriangleLinear (fun j ↦ (v i.val j).val)) ∧
      (⋃ i : A, (L i).symm ⁻¹' referenceTriangleCornerCone (k i)) = {u | 0 ≤ ell u} ∧
      Pairwise (fun i j : A ↦ Disjoint ((L i).symm ⁻¹' referenceTriangleCornerSector (k i))
        ((L j).symm ⁻¹' referenceTriangleCornerSector (k j))) := by
  classical
  intro T A
  have hTF : {s : Finset Plane | s ∈ K.faces ∧ s.card = 3}.Finite :=
    hFinite.subset fun _ h ↦ h.1
  let : Finite T := hTF.to_subtype
  choose v hv using fun s : T ↦ exists_positive_ordered_planar_mesh_face K s.property.1 s.property.2
  let F (s : T) := planarMeshTriangle (fun i ↦ (v s i).val)
  have hFimage (s : T) : F s '' Δ = convexHull ℝ (s.val : Set Plane) :=
    planarMeshTriangle_image_eq_mesh_face K s.property.1 (v s)
  have hHull (s : T) (x : Plane) : x ∈ F s '' Δ ↔ x ∈ convexHull ℝ (s.val : Set Plane) := by
    rw [hFimage s]
  have hDer (s : T) (z : Plane) : fderiv ℝ (F s) z = planarMeshTriangleLinear (fun i ↦ (v s i).val) :=
    ((planarMeshTriangleLinear (fun i ↦ (v s i).val)).hasFDerivAt.const_add (v s 0).val).fderiv
  have hSmooth (s : T) : ContDiff ℝ 1 (F s) :=
    (contDiff_planarMeshTriangle (fun i ↦ (v s i).val)).of_le (by simp)
  have hInj (s : T) : Injective (F s) := by
    intro z q he
    exact planarMeshTriangleLinear_injective _ (hv s) (add_left_cancel he)
  have hOpen (s : T) : IsOpenMap (F s) := by
    let w (i : Fin 3) := (v s i).val
    have hw : 0 < planarEdgeCross (w 1-w 0) (w 2-w 0) := hv s
    have he : (planarMeshTriangleHomeomorph w hw : Plane → Plane) = F s :=
      funext (planarMeshTriangleHomeomorph_apply w hw)
    rw [← he]
    exact (planarMeshTriangleHomeomorph w hw).isOpenMap
  have hCorner (s : T) (hyF : y ∈ F s '' Δ) : ∃ k, F s (referenceTriangleCorner k) = y := by
    have hys := (K.vertex_mem_convexHull_iff hy s.property.1).mp ((hHull s y).mp hyF)
    refine ⟨(v s).symm ⟨y,hys⟩,?_⟩
    rw [show F s (referenceTriangleCorner _) = (v s ((v s).symm ⟨y,hys⟩)).val from
      planarMeshTriangle_at_referenceCorner _ _]
    exact congrArg Subtype.val ((v s).apply_symm_apply _)
  have hRegular (s : T) (k : Fin 3) (_hyk : F s (referenceTriangleCorner k) = y) :
      ContDiffAt ℝ 1 (F s) (referenceTriangleCorner k) ∧
      Injective (fderiv ℝ (F s) (referenceTriangleCorner k)) := by
    rw [hDer]
    exact ⟨(hSmooth s).contDiffAt,planarMeshTriangleLinear_injective _ (hv s)⟩
  have hInterior (s : T) :
      F s '' interior Δ ⊆ interior (convexHull ℝ (s.val : Set Plane)) := by
    apply interior_maximal
    · exact (image_mono interior_subset).trans (hFimage s).subset
    · exact hOpen s _ isOpen_interior
  have hDisjoint : Pairwise (fun i j : T ↦ Disjoint (F i '' interior Δ) (F j '' interior Δ)) :=
    fun i j hne ↦ Disjoint.mono (hInterior i) (hInterior j)
      (disjoint_interior_planarMesh_faces K i.property.1 j.property.1 i.property.2
        j.property.2 (fun he ↦ hne (Subtype.ext he)))
  have hCover : (⋃ s : T, F s '' Δ) = K.space := by
    ext x
    constructor
    · rintro hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      exact K.convexHull_subset_space s.property.1 ((hHull s x).mp hs)
    · intro hx
      obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨t,ht,hsT,ht₃⟩ := hPure s hs
      exact mem_iUnion.mpr ⟨⟨t,ht,ht₃⟩,
        (hHull ⟨t,ht,ht₃⟩ x).mpr (convexHull_mono (Finset.coe_subset.mpr hsT) hxs)⟩
  obtain ⟨k,L,hk,hUniv,hDJ⟩ := exists_tangentFan_of_finite_triangle_cover F y ell
    (fun s ↦ (hSmooth s).continuous.continuousOn) (fun s ↦ (hInj s).injOn)
    hCorner hRegular hDisjoint (by simpa only [hCover] using hNeighborhood)
  let α : A ≃ {s : T // y ∈ F s '' Δ} :=
    Equiv.subtypeEquivRight fun s ↦ (K.vertex_mem_convexHull_iff hy s.property.1).symm.trans (hHull s y).symm
  refine ⟨v,k ∘ α,L ∘ α,hv,?_,?_,?_⟩
  · intro i
    have h := hk (α i)
    refine ⟨?_,h.2.trans (hDer i.val _)⟩
    change (v i.val (k (α i))).val = y
    rw [← planarMeshTriangle_at_referenceCorner (fun j ↦ (v i.val j).val) (k (α i))]
    exact h.1
  · rw [← hUniv]
    ext x
    simp only [mem_iUnion,Function.comp_apply]
    exact ⟨fun ⟨i,hi⟩ ↦ ⟨α i,hi⟩,fun ⟨i,hi⟩ ↦ ⟨α.symm i,by simpa only [α.apply_symm_apply] using hi⟩⟩
  · intro i j hij
    exact hDJ (fun he ↦ hij (α.injective he))

end LeanGeometry.Ilmanen1995
