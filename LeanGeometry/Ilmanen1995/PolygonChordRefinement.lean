module

public import LeanGeometry.Ilmanen1995.InscribedPolygonInsideComplex
import Mathlib.Analysis.Convex.Combination

import Mathlib.Order.Interval.Set.Union
/-! # A polygonal triangulation which respects the original chords -/

namespace LeanGeometry.Ilmanen1995

open Set Function Geometry AffineMap
open LeanEval.Topology.ClassificationOfSurfaces.Moise

local notation "Plane" => Schoenflies.Plane

private def coordinateLinear (i : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

private theorem std_segment_mem (x : Plane) :
    x ∈ segment ℝ (planePoint 0 0) (planePoint 1 0) ↔
      x 1 = 0 ∧ x 0 ∈ Icc (0 : ℝ) 1 := by
  have hl (t : ℝ) :
      lineMap (planePoint 0 0) (planePoint 1 0) t = planePoint t 0 := by
    ext i
    fin_cases i <;> simp [lineMap_apply_module', planePoint]
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [hl]
    exact ⟨rfl,ht⟩
  · rintro ⟨hx,ht⟩
    refine ⟨x 0,ht,?_⟩
    rw [hl]
    ext i
    fin_cases i
    · rfl
    · exact hx.symm

private theorem exists_chord_lines {a b : Plane} (hab : a ≠ b) :
    ∃ f g : Plane →ᵃ[ℝ] ℝ,
      ∀ z : Plane, z ∈ segment ℝ a b ↔ f z = 0 ∧ 0 ≤ g z ∧ g z ≤ 1 := by
  let d := b - a
  let p : Fin 3 → Plane := ![a,b,a + planePoint (-(d 1)) (d 0)]
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hcomp : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra! h
    apply hd
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hp : AffineIndependent ℝ p := by
    apply affineIndependent_plane_triple_of_det_ne_zero
    change d 0 * ((a + planePoint (-(d 1)) (d 0)) - a) 1 -
      d 1 * ((a + planePoint (-(d 1)) (d 0)) - a) 0 ≠ 0
    rw [add_sub_cancel_left]
    simp only [planePoint_apply_one, planePoint_apply_zero]
    rcases hcomp with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (d 1)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (d 0)]
  let e := triangleAffineEquiv p standardTrianglePosition hp standardTrianglePosition_affineIndependent
  let f := (coordinateLinear 1).toAffineMap.comp e.toAffineMap
  let g := (coordinateLinear 0).toAffineMap.comp e.toAffineMap
  have ha : e a = planePoint 0 0 :=
    triangleAffineEquiv_apply p standardTrianglePosition hp standardTrianglePosition_affineIndependent 0
  have hb : e b = planePoint 1 0 :=
    triangleAffineEquiv_apply p standardTrianglePosition hp standardTrianglePosition_affineIndependent 1
  have hSeg : e '' segment ℝ a b = segment ℝ (planePoint 0 0) (planePoint 1 0) := by
    change e.toAffineMap '' segment ℝ a b = _
    rw [← convexHull_pair, e.toAffineMap.image_convexHull, image_pair]
    change convexHull ℝ {e a,e b} = _
    rw [ha,hb,convexHull_pair]
  refine ⟨f,g,fun z ↦ ?_⟩
  have hz : z ∈ segment ℝ a b ↔ e z ∈ e '' segment ℝ a b :=
    ⟨mem_image_of_mem e, fun ⟨w,hw,hwe⟩ ↦ e.injective hwe ▸ hw⟩
  rw [hSeg] at hz
  exact hz.trans (std_segment_mem (e z))

private theorem hull_zero_face_of_one_side (S : Set Plane) (f : Plane →ᵃ[ℝ] ℝ)
    (h : (∀ x ∈ S, 0 ≤ f x) ∨ (∀ x ∈ S, f x ≤ 0)) :
    convexHull ℝ S ∩ {x | f x = 0} = convexHull ℝ (S ∩ {x | f x = 0}) := by
  rcases h with h | h
  · exact convexHull_inter_affine_zero_of_nonneg_set S f h
  · have hNeg : ∀ x ∈ S, 0 ≤ (-f) x := by
      intro x hx
      simpa using h x hx
    simpa using
      convexHull_inter_affine_zero_of_nonneg_set S (-f) hNeg

private theorem hull_inter_positive_halfspace (S : Set Plane) (f : Plane →ᵃ[ℝ] ℝ)
    (h : (∀ x ∈ S, 0 ≤ f x) ∨ (∀ x ∈ S, f x ≤ 0)) :
    convexHull ℝ S ∩ {x | 0 ≤ f x} = convexHull ℝ (S ∩ {x | 0 ≤ f x}) := by
  have hConv : Convex ℝ {x | 0 ≤ f x} := (convex_Ici (0 : ℝ)).affine_preimage f
  rcases h with h | h
  · have hh : convexHull ℝ S ⊆ {x | 0 ≤ f x} := convexHull_min h hConv
    rw [inter_eq_left.mpr hh, inter_eq_left.mpr (show S ⊆ {x | 0 ≤ f x} from h)]
  · have he {T : Set Plane} (hT : ∀ x ∈ T, f x ≤ 0) :
        T ∩ {x | 0 ≤ f x} = T ∩ {x | f x = 0} := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1,le_antisymm (hT x hx.1) hx.2⟩,
        fun hx ↦ ⟨hx.1,show 0 ≤ f x by rw [hx.2]⟩⟩
    have hHull : convexHull ℝ S ⊆ {x | f x ≤ 0} :=
      convexHull_min (show S ⊆ {x | f x ≤ 0} from h)
        ((convex_Iic (0 : ℝ)).affine_preimage f)
    rw [he (T := convexHull ℝ S) hHull, he (T := S) h]
    exact hull_zero_face_of_one_side S f (Or.inr h)

private theorem hull_chord_face (S : Set Plane) {a b : Plane} (f g : Plane →ᵃ[ℝ] ℝ)
    (hChord : ∀ x : Plane, x ∈ segment ℝ a b ↔ f x = 0 ∧ 0 ≤ g x ∧ g x ≤ 1)
    (hf : (∀ x ∈ S, 0 ≤ f x) ∨ (∀ x ∈ S, f x ≤ 0))
    (hg : (∀ x ∈ S, 0 ≤ g x) ∨ (∀ x ∈ S, g x ≤ 0))
    (h1 : (∀ x ∈ S, 0 ≤ (AffineMap.const ℝ Plane (1 : ℝ) - g) x) ∨
      (∀ x ∈ S, (AffineMap.const ℝ Plane (1 : ℝ) - g) x ≤ 0)) :
    convexHull ℝ S ∩ segment ℝ a b = convexHull ℝ (S ∩ segment ℝ a b) := by
  let Z : Set Plane := {x | f x = 0}
  let A : Set Plane := {x | 0 ≤ g x}
  let B : Set Plane := {x | 0 ≤ (AffineMap.const ℝ Plane (1 : ℝ) - g) x}
  have hseg : segment ℝ a b = Z ∩ A ∩ B := by
    ext x
    rw [hChord]
    change f x = 0 ∧ 0 ≤ g x ∧ g x ≤ 1 ↔ (f x = 0 ∧ 0 ≤ g x) ∧ 0 ≤ 1 - g x
    rw [sub_nonneg, and_assoc]
  have hmono {T : Set Plane} {k : Plane →ᵃ[ℝ] ℝ} (hT : T ⊆ S)
      (hk : (∀ x ∈ S, 0 ≤ k x) ∨ (∀ x ∈ S, k x ≤ 0)) :
      (∀ x ∈ T, 0 ≤ k x) ∨ (∀ x ∈ T, k x ≤ 0) :=
    hk.imp (fun hh x hx ↦ hh x (hT hx)) (fun hh x hx ↦ hh x (hT hx))
  rw [hseg, ← inter_assoc, ← inter_assoc, hull_zero_face_of_one_side S f hf]
  rw [hull_inter_positive_halfspace (S ∩ Z) g (hmono inter_subset_left hg)]
  change convexHull ℝ (S ∩ Z ∩ A) ∩
    {x | 0 ≤ (AffineMap.const ℝ Plane (1 : ℝ) - g) x} = convexHull ℝ (S ∩ (Z ∩ A ∩ B))
  rw [hull_inter_positive_halfspace (S ∩ Z ∩ A) _ (hmono (inter_subset_left.trans inter_subset_left) h1)]
  simp only [B,inter_assoc]

private noncomputable def geomPlaneComplex (P : PlaneComplex) : SimplicialComplex ℝ Plane := by
  classical
  let Q : PreAbstractSimplicialComplex P.Vertex :=
    { faces := P.simplexes
      isRelLowerSet_faces := fun s hs ↦ ⟨P.nonempty_of_mem s hs,P.down_closed s hs⟩ }
  refine { Q.map P.position with indep := ?_, inter_subset_convexHull := ?_ }
  · rintro _ ⟨t,ht,rfl⟩
    apply affineIndependent_finset_coe (P.affineIndependent t ht)
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨v,hv⟩,rfl⟩
  · rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    simpa only [Finset.coe_image, Finset.coe_inter, Set.image_inter P.position_injective] using
      (P.face_inter s hs t ht).le

private theorem geomPlaneComplex_space (P : PlaneComplex) :
    (geomPlaneComplex P).space = P.support := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  change (∃ s ∈ (geomPlaneComplex P).faces, x ∈ convexHull ℝ (s : Set Plane)) ↔
    x ∈ ⋃ t ∈ P.simplexes, P.cellCarrier t
  rw [Set.mem_iUnion₂]
  classical
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hx⟩
    exact ⟨t,ht,by simpa only [PlaneComplex.cellCarrier,Finset.coe_image] using hx⟩
  · rintro ⟨t,ht,hx⟩
    exact ⟨t.image P.position,⟨t,ht,rfl⟩,by simpa only [PlaneComplex.cellCarrier,Finset.coe_image] using hx⟩

/-- A finite family of nontrivial chords can be installed in a genuine
triangular mesh. The geometric complex has exactly the original support.
Each chord contained in that support is the union of its actual vertex
and edge faces, including when several original chords are collinear. -/
public theorem exists_simplicial_complex_refining_finite_chords
    {ι : Type*} [Finite ι] (M : TriangleMesh) (a b : ι → Plane) (hne : ∀ i, a i ≠ b i) :
    ∃ K : SimplicialComplex ℝ Plane, K.faces.Finite ∧ K.space = M.toPlaneComplex.support ∧
      (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) ∧
      ∀ i, segment ℝ (a i) (b i) ⊆ M.toPlaneComplex.support →
        segment ℝ (a i) (b i) =
          ⋃ s : {s : Finset Plane // s ∈ K.faces ∧ s.card ≤ 2 ∧
            (s : Set Plane) ⊆ segment ℝ (a i) (b i)}, convexHull ℝ (s.val : Set Plane) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose f g hSegment using fun i ↦ exists_chord_lines (hne i)
  let g' (i : ι) := AffineMap.const ℝ Plane (1 : ℝ) - g i
  let lines : List (Plane →ᵃ[ℝ] ℝ) :=
    (Finset.univ : Finset ι).toList.flatMap (fun i ↦ [f i,g i,g' i])
  let N := M.refineByLines lines
  let P := N.toPlaneComplex
  let K := geomPlaneComplex P
  have hSpace : K.space = M.toPlaneComplex.support :=
    (geomPlaneComplex_space P).trans (M.refineByLines_support lines)
  have hFinite : K.faces.Finite := by
    change ((fun t : Finset P.Vertex ↦ t.image P.position) '' (P.simplexes : Set _)).Finite
    exact P.simplexes.finite_toSet.image _
  have hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨t,ht,hst,hc⟩ := N.toPlaneComplex_isPure2 s hs
    refine ⟨t.image P.position,⟨t,ht,rfl⟩,Finset.image_subset_image hst,?_⟩
    rw [Finset.card_image_of_injective _ P.position_injective,hc]
  refine ⟨K,hFinite,hSpace,hPure,?_⟩
  intro i hContained
  apply subset_antisymm
  · intro x hx
    have hxN : x ∈ P.support := (M.refineByLines_support lines).symm ▸ hContained hx
    rw [TriangleMesh.toPlaneComplex_support] at hxN
    obtain ⟨t,ht,hxt⟩ := Set.mem_iUnion₂.mp hxN
    let S := N.position '' (t : Set N.Vertex)
    let seg := segment ℝ (a i) (b i)
    have hMono (k : Plane →ᵃ[ℝ] ℝ) (hk : k ∈ [f i,g i,g' i]) :
        (∀ z ∈ S, 0 ≤ k z) ∨ (∀ z ∈ S, k z ≤ 0) := by
      have hmem : k ∈ lines := List.mem_flatMap.mpr ⟨i,by simp,hk⟩
      exact (M.refineByLines_isMonochromatic_of_mem lines hmem t ht).imp
        (fun h _ ⟨v,hv,he⟩ ↦ he ▸ h v hv) (fun h _ ⟨v,hv,he⟩ ↦ he ▸ h v hv)
    have hClipped : x ∈ convexHull ℝ (S ∩ seg) :=
      hull_chord_face S (f i) (g i) (hSegment i) (hMono _ (by simp))
        (hMono _ (by simp)) (hMono (g' i) (by simp)) ▸
          (show x ∈ convexHull ℝ S ∩ seg from ⟨hxt,hx⟩)
    let s := (t.image N.position).filter (fun z ↦ z ∈ seg)
    have hsSet : (s : Set Plane) = S ∩ seg := by
      ext z
      simp [s,S,Finset.mem_image]
    have hsNE : s.Nonempty := by
      rw [← hsSet] at hClipped
      exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hClipped⟩)
    have htP : t ∈ P.simplexes :=
      N.mem_faces_iff.mpr ⟨Finset.card_pos.mp (by rw [N.card_triangle t ht]; omega),
        t, ht, subset_rfl⟩
    have hsFace : s ∈ K.faces := K.down_closed
      (show t.image N.position ∈ K.faces from ⟨t,htP,rfl⟩)
      (Finset.filter_subset _ _) hsNE
    have hsLine : (s : Set Plane) ⊆ seg := hsSet ▸ inter_subset_right
    have hsCard : s.card ≤ 2 := by
      have hseg : seg = convexHull ℝ ({a i,b i} : Set Plane) := (convexHull_pair (𝕜 := ℝ) _ _).symm
      have hspan : (s : Set Plane) ⊆ affineSpan ℝ (({a i,b i} : Finset Plane) : Set Plane) := by
        simpa only [Finset.coe_insert,Finset.coe_singleton] using
          hsLine.trans (hseg.symm ▸ convexHull_subset_affineSpan (𝕜 := ℝ) ({a i,b i} : Set Plane))
      exact ((K.indep hsFace).card_le_card_of_subset_affineSpan hspan).trans
        (Finset.card_insert_le .. |>.trans (by simp))
    exact Set.mem_iUnion.mpr ⟨⟨s,hsFace,hsCard,hsLine⟩,hsSet.symm ▸ hClipped⟩
  · intro x hx
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
    exact convexHull_min s.property.2.2 (convex_segment (𝕜 := ℝ) _ _) hs

/-- The genuine bounded side of a simple polygon has a finite pure
geometric triangulation that respects each original side. -/
public theorem exists_inside_simplicial_complex_respecting_polygon_chords
    {m : ℕ} (P : Schoenflies.PrePolygon m) :
    ∃ K : SimplicialComplex ℝ Plane, K.faces.Finite ∧ K.space = closure (Schoenflies.inside P.carrier) ∧
      frontier K.space = P.carrier ∧ (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) ∧
      ∀ i : ZMod (m+3), P.edge i =
        ⋃ s : {s : Finset Plane // s ∈ K.faces ∧ s.card ≤ 2 ∧ (s : Set Plane) ⊆ P.edge i},
          convexHull ℝ (s.val : Set Plane) := by
  obtain ⟨M,hM,hMF⟩ := P.exists_triangle_mesh_inside
  obtain ⟨K,hKF,hKS,hPure,hChord⟩ := exists_simplicial_complex_refining_finite_chords M P.vertex
    (fun i ↦ P.vertex (i+1)) P.vertex_ne_succ
  refine ⟨K,hKF,hKS.trans hM,hKS.symm ▸ hMF,hPure,fun i ↦ hChord i ?_⟩
  change P.edge i ⊆ M.toPlaneComplex.support
  calc
    P.edge i ⊆ P.carrier := subset_iUnion P.edge i
    _ = frontier M.toPlaneComplex.support := hMF.symm
    _ ⊆ M.toPlaneComplex.support :=
      frontier_subset_closure.trans M.toPlaneComplex.isCompact_support.isClosed.closure_subset

private theorem hull_chord_pair_eq_interval (a b : Plane) (p q : ℝ) :
    convexHull ℝ ({lineMap a b p,lineMap a b q} : Set Plane) =
      lineMap a b '' Icc (min p q) (max p q) := by
  rw [← image_pair, ← (lineMap a b).image_convexHull, convexHull_pair, segment_eq_Icc']

private theorem chord_parameter_has_covering_face
    (K : SimplicialComplex ℝ Plane) {a b : Plane} (hne : a ≠ b)
    (hCover : segment ℝ a b ⊆
      ⋃ s : {s : Finset Plane // s ∈ K.faces ∧ s.card ≤ 2 ∧ (s : Set Plane) ⊆ segment ℝ a b},
        convexHull ℝ (s.val : Set Plane)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ Icc (0 : ℝ) 1, ∃ q ∈ Icc (0 : ℝ) 1,
      p ≤ t ∧ t ≤ q ∧ ({lineMap a b p,lineMap a b q} : Finset Plane) ∈ K.faces := by
  classical
  obtain ⟨F,hF⟩ := Set.mem_iUnion.mp (hCover (lineMap_mem_segment ℝ a b ht))
  have hx (u : Plane) (hu : u ∈ F.val) :
      ∃ s ∈ Icc (0 : ℝ) 1, lineMap a b s = u := by
    have h := F.property.2.2 (show u ∈ (F.val : Set Plane) from hu)
    rwa [segment_eq_image_lineMap] at h
  have hc : 0 < F.val.card := (K.nonempty_of_mem_faces F.property.1).card_pos
  have hle := F.property.2.1
  rcases (show F.val.card = 1 ∨ F.val.card = 2 by omega) with h₁ | h₂
  · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h₁
    obtain ⟨s,hs,hsu⟩ := hx u (by rw [hu]; simp)
    have htu : lineMap a b t = u := by simpa [hu] using hF
    have he : t = s := (lineMap_injective ℝ hne) (htu.trans hsu.symm)
    refine ⟨t,ht,t,ht,le_rfl,le_rfl,?_⟩
    simpa [he,hsu,hu] using F.property.1
  · obtain ⟨u,v,_,huv⟩ := Finset.card_eq_two.mp h₂
    obtain ⟨p,hp,hpu⟩ := hx u (by rw [huv]; simp)
    obtain ⟨q,hq,hqv⟩ := hx v (by rw [huv]; simp)
    change lineMap a b t ∈ convexHull ℝ (F.val : Set Plane) at hF
    rw [huv, Finset.coe_insert, Finset.coe_singleton, ← hpu, ← hqv, hull_chord_pair_eq_interval] at hF
    obtain ⟨s,hs,hst⟩ := hF
    have hst' : s = t := (lineMap_injective ℝ hne) hst
    rw [hst'] at hs
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq,max_eq_right hpq] at hs
      exact ⟨p,hp,q,hq,hs.1,hs.2,by rw [hpu,hqv,← huv]; exact F.property.1⟩
    · rw [min_eq_right hqp,max_eq_left hqp] at hs
      exact ⟨q,hq,p,hp,hs.1,hs.2,by rw [hpu,hqv, Finset.pair_comm,← huv]; exact F.property.1⟩

private theorem parameter_in_closed_interval_cell {n : ℕ} (hn : 0 < n)
    (p : Fin (n+1) → ℝ) (hp : StrictMono p) {t : ℝ}
    (ht : t ∈ Icc (p 0) (p (Fin.last n))) :
    ∃ j : Fin n, t ∈ Icc (p j.castSucc) (p j.succ) := by
  rcases ht.1.eq_or_lt with he | hlt
  · let j : Fin n := ⟨0,hn⟩
    have hj : j.castSucc = 0 := rfl
    have h' : p j.castSucc < p j.succ := hp Fin.castSucc_lt_succ
    rw [hj,he] at h'
    exact ⟨j,by simpa only [hj] using he.le,h'.le⟩
  · let f (k : ℕ) := if h : k < n + 1 then p ⟨k,h⟩ else p 0
    have h0 : f 0 = p 0 := by simp [f]
    have he : f n = p (Fin.last n) := by simp [f,Fin.last]
    have ht' : t ∈ Ioc (f 0) (f n) := by rw [h0,he]; exact ⟨hlt,ht.2⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc n f ht')
    obtain ⟨hjRange,hjI⟩ := mem_iUnion.mp hj
    have hjLt := Finset.mem_range.mp hjRange
    let k : Fin n := ⟨j,hjLt⟩
    have hL : f j = p k.castSucc := by
      simp only [f,dite_eq_left (Nat.lt_succ_of_lt hjLt)]
      rfl
    have hR : f (j+1) = p k.succ := by
      simp only [f,dite_eq_left (Nat.succ_lt_succ hjLt)]
      rfl
    exact ⟨k,hL ▸ hjI.1.le,hR ▸ hjI.2⟩

/-- The genuine mesh vertices on a covered chord, read in its original
affine parameter, give a strictly ordered subdivision with exact endpoints.
Every consecutive pair is a genuine mesh edge, because an edge cannot
pass through an additional mesh vertex. -/
public theorem exists_ordered_chord_edge_subdivision
    (K : SimplicialComplex ℝ Plane) (hFinite : K.faces.Finite) {a b : Plane} (hne : a ≠ b)
    (hCover : segment ℝ a b ⊆
      ⋃ s : {s : Finset Plane // s ∈ K.faces ∧ s.card ≤ 2 ∧ (s : Set Plane) ⊆ segment ℝ a b},
        convexHull ℝ (s.val : Set Plane)) :
    ∃ (n : ℕ) (p : Fin (n+1) → ℝ), 0 < n ∧ StrictMono p ∧ p 0 = 0 ∧ p (Fin.last n) = 1 ∧
      Set.range p = {t ∈ Icc (0 : ℝ) 1 | lineMap a b t ∈ K.vertices} ∧
      (∀ i : Fin n, ({lineMap a b (p i.castSucc),lineMap a b (p i.succ)} : Finset Plane) ∈ K.faces) ∧
      segment ℝ a b = ⋃ i : Fin n, segment ℝ (lineMap a b (p i.castSucc)) (lineMap a b (p i.succ)) := by
  classical
  let V := {t ∈ Icc (0 : ℝ) 1 | lineMap a b t ∈ K.vertices}
  have hFV : K.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hFinite.biUnion (fun s _ ↦ s.finite_toSet)
  have hFin : V.Finite :=
    hFV.of_injOn (f := lineMap a b) (fun _ h ↦ h.2) (lineMap_injective ℝ hne).injOn
  let W := hFin.toFinset
  have hW : (W : Set ℝ) = V := hFin.coe_toFinset
  have hVertex {p q : ℝ} (h : ({lineMap a b p,lineMap a b q} : Finset Plane) ∈ K.faces) :
      lineMap a b p ∈ K.vertices ∧ lineMap a b q ∈ K.vertices := by
    have mk {x : Plane} (hx : x ∈ ({lineMap a b p,lineMap a b q} : Finset Plane)) : x ∈ K.vertices :=
      K.down_closed h (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    exact ⟨mk (by simp),mk (by simp)⟩
  have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have h0 : (0 : ℝ) ∈ V := by
    obtain ⟨p,hp,q,_,hp₀,_,hE⟩ := chord_parameter_has_covering_face K hne hCover h01
    have he := le_antisymm hp₀ hp.1
    exact ⟨h01,he ▸ (hVertex hE).1⟩
  have h1 : (1 : ℝ) ∈ V := by
    obtain ⟨p,_,q,hq,_,h₁q,hE⟩ := chord_parameter_has_covering_face K hne hCover h11
    have he := le_antisymm hq.2 h₁q
    exact ⟨h11,he ▸ (hVertex hE).2⟩
  have hCard : 2 ≤ W.card := by
    have hSub : ({0,1} : Finset ℝ) ⊆ W := by
      intro x hx
      rw [Finset.mem_insert,Finset.mem_singleton] at hx
      change x ∈ (W : Set ℝ)
      rw [hW]
      exact hx.elim (fun hx ↦ hx.symm ▸ h0) (fun hx ↦ hx.symm ▸ h1)
    have := Finset.card_le_card hSub
    simpa using this
  let n := W.card - 1
  have hn : 0 < n := by dsimp [n]; omega
  have hCn : W.card = n+1 := by dsimp [n]; omega
  let p : Fin (n+1) ↪o ℝ := W.orderEmbOfFin hCn
  have hp := p.strictMono
  have hr : Set.range p = V := (W.range_orderEmbOfFin hCn).trans hW
  have hpV (i : Fin (n+1)) : p i ∈ V := hr ▸ mem_range_self i
  obtain ⟨i₀,hi₀⟩ := hr.symm ▸ h0
  obtain ⟨i₁,hi₁⟩ := hr.symm ▸ h1
  have hp₀ : p 0 = 0 := le_antisymm ((hp.monotone (Fin.zero_le i₀)).trans_eq hi₀) (hpV 0).1.1
  have hp₁ : p (Fin.last n) = 1 :=
    le_antisymm (hpV (Fin.last n)).1.2 (hi₁.ge.trans (hp.monotone (Fin.le_last i₁)))
  refine ⟨n,p,hn,hp,hp₀,hp₁,hr,?_,?_⟩
  · intro i
    let l := p i.castSucc
    let u := p i.succ
    let t := (l+u)/2
    have hlu : l < u := hp Fin.castSucc_lt_succ
    have hlt : l < t := by dsimp [t]; linarith
    have htu : t < u := by dsimp [t]; linarith
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(hpV i.castSucc).1.1.trans hlt.le,htu.le.trans (hpV i.succ).1.2⟩
    have hNo (z : ℝ) (hz : z ∈ V) : ¬ (l < z ∧ z < u) := by
      obtain ⟨j,rfl⟩ := hr.symm ▸ hz
      intro ⟨hl,hu⟩
      have hl' := hp.lt_iff_lt.mp hl
      have hu' := hp.lt_iff_lt.mp hu
      change (i : ℕ) < (j : ℕ) at hl'
      change (j : ℕ) < (i : ℕ)+1 at hu'
      omega
    obtain ⟨s,hs,v,hv,hst,htv,hE⟩ := chord_parameter_has_covering_face K hne hCover ht
    have hsV : s ∈ V := ⟨hs,(hVertex hE).1⟩
    have hvV : v ∈ V := ⟨hv,(hVertex hE).2⟩
    have hsl : s ≤ l := le_of_not_gt (fun h ↦ hNo s hsV ⟨h,hst.trans_lt htu⟩)
    have huv : u ≤ v := le_of_not_gt (fun h ↦ hNo v hvV ⟨hlt.trans_le htv,h⟩)
    let E : Finset Plane := {lineMap a b s,lineMap a b v}
    have hHull (w : ℝ) (hw : w ∈ Icc l u) : lineMap a b w ∈ convexHull ℝ (E : Set Plane) := by
      rw [show (E : Set Plane) = {lineMap a b s,lineMap a b v} from by simp [E],
        hull_chord_pair_eq_interval,min_eq_left (hst.trans htv),max_eq_right (hst.trans htv)]
      exact mem_image_of_mem _ ⟨hsl.trans hw.1,hw.2.trans huv⟩
    have hlE := (K.vertex_mem_convexHull_iff (hpV i.castSucc).2 hE).mp
      (hHull l ⟨le_rfl,hlu.le⟩)
    have huE := (K.vertex_mem_convexHull_iff (hpV i.succ).2 hE).mp
      (hHull u ⟨hlu.le,le_rfl⟩)
    exact K.down_closed hE (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      (show lineMap a b l ∈ E ∧ lineMap a b u ∈ E from ⟨hlE,huE⟩)) (by simp)
  · apply subset_antisymm
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ a b).subset hx
      obtain ⟨i,hi⟩ := parameter_in_closed_interval_cell hn p hp (by simpa only [hp₀,hp₁] using ht)
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [← convexHull_pair, hull_chord_pair_eq_interval, min_eq_left (hp Fin.castSucc_lt_succ).le,
        max_eq_right (hp Fin.castSucc_lt_succ).le]
      exact mem_image_of_mem _ hi
    · intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact (convex_segment (𝕜 := ℝ) a b).segment_subset
        (lineMap_mem_segment _ _ _ (hpV i.castSucc).1) (lineMap_mem_segment _ _ _ (hpV i.succ).1) hi

/-- The finite pure triangulation of the actual bounded Jordan region
comes with an ordered boundary refinement on every original chord.
The subdivision nodes are precisely the actual mesh vertices on that
chord, in its original affine fraction. -/
public theorem exists_inside_simplicial_complex_with_ordered_polygon_chords
    {m : ℕ} (P : Schoenflies.PrePolygon m) :
    ∃ K : SimplicialComplex ℝ Plane, K.faces.Finite ∧ K.space = closure (Schoenflies.inside P.carrier) ∧
      frontier K.space = P.carrier ∧ (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) ∧
      ∀ i : ZMod (m+3), ∃ (n : ℕ) (p : Fin (n+1) → ℝ),
        let l := lineMap (P.vertex i) (P.vertex (i+1))
        0 < n ∧ StrictMono p ∧ p 0 = 0 ∧ p (Fin.last n) = 1 ∧
        Set.range p = {t ∈ Icc (0 : ℝ) 1 | l t ∈ K.vertices} ∧
        (∀ j : Fin n, ({l (p j.castSucc),l (p j.succ)} : Finset Plane) ∈ K.faces) ∧
        P.edge i = ⋃ j : Fin n, segment ℝ (l (p j.castSucc)) (l (p j.succ)) := by
  obtain ⟨K,hF,hSpace,hFront,hPure,hCover⟩ := exists_inside_simplicial_complex_respecting_polygon_chords P
  exact ⟨K,hF,hSpace,hFront,hPure,fun i ↦
    exists_ordered_chord_edge_subdivision K hF (P.vertex_ne_succ i) (hCover i).subset⟩

end LeanGeometry.Ilmanen1995
