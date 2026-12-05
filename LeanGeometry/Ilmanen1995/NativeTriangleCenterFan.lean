module

public import LeanGeometry.Ilmanen1995.AffineTriangleCenterFan
import all LeanGeometry.Ilmanen1995.PlanarMeshVertexFan

/-! # Affine center fans in the physical coordinates of a core triangle -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

/-- The actual affine chart of any positively ordered nondegenerate
triangle carries its reference fan to a geometric fan. The center is
the physical image of the prescribed strict interior coordinate. Each
subdivided outside edge keeps its literal parameter in the parent face,
and every common radial segment has the prescribed reversed path. -/
public theorem planarTriangle_centerFan
    (V : Fin 3 → Plane) (hV : 0 < planarEdgeCross (V 1-V 0) (V 2-V 0))
    (w : Plane) (hx : 0 < w.1) (hy : 0 < w.2) (hxy : w.1+w.2 < 1)
    (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i+1) → ℝ)
    (hp : ∀ i, StrictMono (p i)) (h₀ : ∀ i, p i 0 = 0) (h₁ : ∀ i, p i (Fin.last (n i)) = 1) :
    let P := planarMeshTriangle V
    let c := P w
    let Child := Σ i : Fin 3, Fin (n i)
    let u (j : Child) := P (coordinateTriangleEdge j.1 (p j.1 j.2.castSucc))
    let v (j : Child) := P (coordinateTriangleEdge j.1 (p j.1 j.2.succ))
    let next := refinedChordSuccessor (finRotate 3) n hn
    let A (j : Child) := planarMeshTriangle ![c,u j,v j]
    (⋃ j, A j '' Δ) = P '' Δ ∧
    (∀ j z, 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (A j) z (1,0),fderiv ℝ (A j) z (0,1)]) ∧
    (∀ j t, A j (coordinateTriangleEdge 1 t) =
      P (coordinateTriangleEdge j.1 (lineMap (p j.1 j.2.castSucc) (p j.1 j.2.succ) t))) ∧
    (∀ j t, A j (coordinateTriangleEdge 2 t) = A (next j) (coordinateTriangleEdge 0 (1-t))) ∧
    ∀ j k, A j '' Δ ∩ A k '' Δ =
      insert c (⋃ z ∈ segment ℝ (u j) (v j) ∩ segment ℝ (u k) (v k), segment ℝ c z) := by
  intro P c Child u v next A
  let D := planarMeshTriangleLinear V
  let E : Plane →ᵃ[ℝ] Plane := AffineMap.const ℝ Plane (V 0) + D.toLinearMap.toAffineMap
  have hE : (E : Plane → Plane) = P := rfl
  have hP : Injective P := (planarMeshTriangleHomeomorph V hV).injective
  have hSeg (a b : Plane) : P '' segment ℝ a b = segment ℝ (P a) (P b) := hE ▸ image_segment ℝ E a b
  let l (j : Child) := coordinateTriangleEdge j.1 (p j.1 j.2.castSucc)
  let r (j : Child) := coordinateTriangleEdge j.1 (p j.1 j.2.succ)
  let B (j : Child) := planarMeshTriangle ![w,l j,r j]
  obtain ⟨hCover,hPos,hOuter,hJoin,hMeet⟩ := referenceTriangle_centerFan w hx hy hxy n hn p hp h₀ h₁
  have hMap (j : Child) : A j = P ∘ B j := by
    funext z
    change planarMeshTriangle ![P w,P (l j),P (r j)] z =
      P (planarMeshTriangle ![w,l j,r j] z)
    ext <;> simp [P,planarMeshTriangle_apply] <;> ring
  have hDP (z : Plane) : fderiv ℝ P z = D :=
    (D.hasFDerivAt.const_add (V 0)).fderiv
  have hD : 0 < D.toLinearMap.det := by
    have h := basis_det_fderiv_planarMeshTriangle V (0,0)
    change (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ P (0,0) (1,0),fderiv ℝ P (0,0) (0,1)] = _ at h
    rw [hDP] at h
    have he : (![D (1,0),D (0,1)] : Fin 2 → Plane) = D.toLinearMap ∘ Module.Basis.finTwoProd ℝ := by
      funext i
      fin_cases i <;> simp
    rw [he,Module.Basis.det_comp,Module.Basis.det_self,mul_one] at h
    rw [h]
    exact hV
  have hImages (j : Child) : A j '' Δ = P '' (B j '' Δ) := by rw [hMap,image_comp]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp_rw [hImages,← image_iUnion]
    exact congrArg (Set.image P) hCover
  · intro j z
    have hPD : DifferentiableAt ℝ P (B j z) :=
      (D.hasFDerivAt.const_add (V 0)).differentiableAt
    have hBD : DifferentiableAt ℝ (B j) z :=
      ((contDiff_planarMeshTriangle ![w,l j,r j]).differentiable (by simp)).differentiableAt
    rw [hMap,fderiv_comp z hPD hBD,hDP]
    let L := fderiv ℝ (B j) z
    have he : (![D (L (1,0)),D (L (0,1))] : Fin 2 → Plane) = D.toLinearMap ∘ ![L (1,0),L (0,1)] := by
      funext i
      fin_cases i <;> rfl
    change 0 < (Module.Basis.finTwoProd ℝ).det ![D (L (1,0)),D (L (0,1))]
    rw [he,Module.Basis.det_comp]
    exact mul_pos hD (hPos j z)
  · intro j t
    rw [hMap]
    exact congrArg P (hOuter j t)
  · intro j t
    rw [hMap,hMap]
    exact congrArg P (hJoin j t)
  · intro j k
    rw [hImages,hImages,← image_inter hP,hMeet,image_insert_eq]
    congr 1
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨q,hq,hy⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨P q,
        ⟨hSeg _ _ ▸ mem_image_of_mem _ hq.1,hSeg _ _ ▸ mem_image_of_mem _ hq.2⟩,
        hSeg _ _ ▸ mem_image_of_mem _ hy⟩
    · intro hz
      obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp hz
      have hq : y ∈ P '' (segment ℝ (l j) (r j) ∩ segment ℝ (l k) (r k)) := by
        rw [image_inter hP,hSeg,hSeg]
        exact hy
      obtain ⟨q,hq,rfl⟩ := hq
      obtain ⟨a,ha,rfl⟩ := (hSeg w q).symm ▸ hz
      exact mem_image_of_mem _ (mem_iUnion₂.mpr ⟨q,hq,ha⟩)

end LeanGeometry.Ilmanen1995
