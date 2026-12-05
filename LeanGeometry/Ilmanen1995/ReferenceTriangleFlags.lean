module

public import LeanGeometry.Ilmanen1995.AffineTriangleCenterFan
import all LeanGeometry.Ilmanen1995.AffineTriangleCenterFan
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The six affine barycentric flags of the reference triangle -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

/-- The actual reference position of an old vertex of the triangle. -/
@[expose] public def referenceFlagCorner (i : Fin 3) : Plane := ![(0,0),(1,0),(0,1)] i

/-- Which vertex of a directed old side is in the flag. -/
@[expose] public def referenceFlagCornerIndex (i : Fin 3) (finish : Bool) : Fin 3 :=
  if finish then finRotate 3 i else i

/-- The flag is ordered as vertex, edge midpoint, and triangle center. -/
@[expose] public noncomputable def referenceFlagTriangle (i : Fin 3) (finish : Bool) : Plane → Plane :=
  planarMeshTriangle ![referenceFlagCorner (referenceFlagCornerIndex i finish),
    coordinateTriangleEdge i (1/2 : ℝ), (1/3,1/3)]

/-- Barycentric coordinates of the original oriented reference simplex. -/
@[expose] public def referenceTriangleWeight (p : Plane) (i : Fin 3) : ℝ :=
  ![1-p.1-p.2,p.1,p.2] i

/-- The smallest old barycentric coordinate. -/
@[expose] public noncomputable def referenceFlagMinimum (p : Plane) : ℝ :=
  min (referenceTriangleWeight p 0) (min (referenceTriangleWeight p 1) (referenceTriangleWeight p 2))

/-- The coefficient of the center in the barycentric subdivision. -/
@[expose] public noncomputable def referenceFlagCenterWeight (p : Plane) : ℝ :=
  3 * referenceFlagMinimum p

/-- The coefficient of an old edge midpoint, indexed by its directed
side in the old reference triangle. -/
@[expose] public noncomputable def referenceFlagEdgeWeight (p : Plane) (i : Fin 3) : ℝ :=
  2 * (min (referenceTriangleWeight p i) (referenceTriangleWeight p (finRotate 3 i)) -
    referenceFlagMinimum p)

/-- The coefficient of an old vertex, indexed in the reference triangle. -/
@[expose] public noncomputable def referenceFlagVertexWeight (p : Plane) (i : Fin 3) : ℝ :=
  max (referenceTriangleWeight p i -
    max (referenceTriangleWeight p (finRotate 3 i))
      (referenceTriangleWeight p (finRotate 3 (finRotate 3 i)))) 0

private theorem rotate_zero : finRotate 3 (0 : Fin 3) = 1 := rfl
private theorem rotate_one : finRotate 3 (1 : Fin 3) = 2 := rfl
private theorem rotate_two : finRotate 3 (2 : Fin 3) = 0 := rfl

/-- Read the three old weights on a flag. The center contributes equally
to all three, and the midpoint contributes equally to its two ends. -/
public theorem referenceTriangleWeight_flag
    (i : Fin 3) (finish : Bool) (z : Plane) (j : Fin 3) :
    referenceTriangleWeight (referenceFlagTriangle i finish z) j =
      if j = referenceFlagCornerIndex i finish then 1-z.1-z.2+z.1/2+z.2/3
      else if j = referenceFlagCornerIndex i (!finish) then z.1/2+z.2/3 else z.2/3 := by
  fin_cases i <;> cases finish <;> fin_cases j <;>
    norm_num [referenceTriangleWeight,referenceFlagTriangle,referenceFlagCornerIndex,
      referenceFlagCorner,coordinateTriangleEdge,planarMeshTriangle_apply,
      rotate_zero,rotate_one,rotate_two] <;> ring

/-- The global weight formulas exactly recover the affine coordinates
on each flag, including all shared edges and all vertices. -/
public theorem referenceFlagWeights_on_flag
    (i : Fin 3) (finish : Bool) {z : Plane} (hz : z ∈ Δ) :
    let p := referenceFlagTriangle i finish z
    referenceFlagCenterWeight p = z.2 ∧
      (∀ j, referenceFlagEdgeWeight p j = if j = i then z.1 else 0) ∧
      ∀ j, referenceFlagVertexWeight p j =
        if j = referenceFlagCornerIndex i finish then 1-z.1-z.2 else 0 := by
  intro p
  let A := 1-z.1-z.2+z.1/2+z.2/3
  let B := z.1/2+z.2/3
  let C := z.2/3
  have hBA : B ≤ A := by dsimp [A,B]; linarith [hz.2.2]
  have hCB : C ≤ B := by dsimp [B,C]; linarith [hz.1.1]
  have hCA : C ≤ A := hCB.trans hBA
  have hAC : 0 ≤ A-B := sub_nonneg.mpr hBA
  have hBA' : B-A ≤ 0 := sub_nonpos.mpr hBA
  have hCA' : C-A ≤ 0 := sub_nonpos.mpr hCA
  have hMin : referenceFlagMinimum p = C := by
    change min (referenceTriangleWeight (referenceFlagTriangle i finish z) 0)
      (min (referenceTriangleWeight (referenceFlagTriangle i finish z) 1)
        (referenceTriangleWeight (referenceFlagTriangle i finish z) 2)) = C
    simp only [referenceTriangleWeight_flag]
    change min (if (0 : Fin 3) = referenceFlagCornerIndex i finish then A
      else if (0 : Fin 3) = referenceFlagCornerIndex i (!finish) then B else C)
      (min (if (1 : Fin 3) = referenceFlagCornerIndex i finish then A
        else if (1 : Fin 3) = referenceFlagCornerIndex i (!finish) then B else C)
      (if (2 : Fin 3) = referenceFlagCornerIndex i finish then A
        else if (2 : Fin 3) = referenceFlagCornerIndex i (!finish) then B else C)) = C
    fin_cases i <;> cases finish <;>
      norm_num [referenceFlagCornerIndex,rotate_zero,rotate_one,rotate_two,
        min_eq_left hBA,min_eq_right hBA,min_eq_left hCB,min_eq_right hCB,
        min_eq_left hCA,min_eq_right hCA]
  refine ⟨?_,?_,?_⟩
  · rw [referenceFlagCenterWeight,hMin]
    dsimp [C]
    ring
  · intro j
    rw [referenceFlagEdgeWeight,hMin]
    have hW (j : Fin 3) : referenceTriangleWeight p j =
        if j = referenceFlagCornerIndex i finish then A
        else if j = referenceFlagCornerIndex i (!finish) then B else C :=
      referenceTriangleWeight_flag i finish z j
    rw [hW,hW]
    fin_cases i <;> cases finish <;> fin_cases j <;>
      norm_num [referenceFlagCornerIndex,rotate_zero,rotate_one,rotate_two,
        min_eq_left hBA,min_eq_right hBA,min_eq_left hCB,min_eq_right hCB,
        min_eq_left hCA,min_eq_right hCA] <;> dsimp [B,C] <;> ring
  · intro j
    rw [referenceFlagVertexWeight]
    have hW (j : Fin 3) : referenceTriangleWeight p j =
        if j = referenceFlagCornerIndex i finish then A
        else if j = referenceFlagCornerIndex i (!finish) then B else C :=
      referenceTriangleWeight_flag i finish z j
    rw [hW,hW,hW]
    fin_cases i <;> cases finish <;> fin_cases j <;>
      norm_num [referenceFlagCornerIndex,rotate_zero,rotate_one,rotate_two,
        max_eq_left hBA,max_eq_right hBA,max_eq_left hCB,max_eq_right hCB,
        max_eq_left hCA,max_eq_right hCA,max_eq_left hAC,max_eq_right hBA',max_eq_right hCA'] <;>
      dsimp [A,B] <;> ring

private theorem meshTriangle_image_eq_hull (a b c : Plane) :
    planarMeshTriangle ![a,b,c] '' Δ = convexHull ℝ ({a,b,c} : Set Plane) := by
  rw [center_triangle_image,convexHull_insert (insert_nonempty b {c}),
    convexHull_pair,convexJoin_singleton_left]

private theorem referenceFlagCorner_eq_side (i : Fin 3) (finish : Bool) :
    referenceFlagCorner (referenceFlagCornerIndex i finish) =
      coordinateTriangleEdge i (if finish then 1 else 0) := by
  fin_cases i <;> cases finish <;> norm_num [referenceFlagCornerIndex,referenceFlagCorner,
    coordinateTriangleEdge,rotate_zero,rotate_one,rotate_two]

/-- The six actual closed flag triangles cover the original standard
triangle. At this stage no gluing information is needed. -/
public theorem iUnion_referenceFlagTriangles :
    (⋃ i : Fin 3, ⋃ finish : Bool, referenceFlagTriangle i finish '' Δ) = Δ := by
  let n : Fin 3 → ℕ := fun _ ↦ 2
  let p : ∀ i, Fin (n i+1) → ℝ := fun _ ↦ ![0,1/2,1]
  have hp : ∀ i, StrictMono (p i) := by
    intro i
    change StrictMono (![0,1/2,1] : Fin 3 → ℝ)
    intro j l h
    fin_cases j <;> fin_cases l <;> norm_num at *
  have h := (referenceTriangle_centerFan (1/3,1/3)
    (by norm_num) (by norm_num) (by norm_num) n (fun _ ↦ by decide) p hp
    (fun _ ↦ rfl) (fun _ ↦ rfl)).1
  rw [iUnion_sigma] at h
  refine Eq.trans ?_ h
  apply iUnion_congr
  intro i
  ext z
  have hFalse : referenceFlagTriangle i false '' Δ =
      planarMeshTriangle ![(1/3,1/3),coordinateTriangleEdge i 0,coordinateTriangleEdge i (1/2 : ℝ)] '' Δ := by
    rw [referenceFlagTriangle,meshTriangle_image_eq_hull,meshTriangle_image_eq_hull,
      referenceFlagCorner_eq_side]
    congr 1
    ext x
    simp only [Bool.false_eq_true,ite_false,mem_insert_iff,mem_singleton_iff]
    tauto
  have hTrue : referenceFlagTriangle i true '' Δ =
      planarMeshTriangle ![(1/3,1/3),coordinateTriangleEdge i (1/2 : ℝ),coordinateTriangleEdge i 1] '' Δ := by
    rw [referenceFlagTriangle,meshTriangle_image_eq_hull,meshTriangle_image_eq_hull,
      referenceFlagCorner_eq_side]
    congr 1
    ext x
    simp only [ite_true,mem_insert_iff,mem_singleton_iff]
    tauto
  constructor
  · intro hz
    obtain ⟨f,hf⟩ := mem_iUnion.mp hz
    cases f
    · exact mem_iUnion.mpr ⟨(0 : Fin 2),hFalse ▸ hf⟩
    · exact mem_iUnion.mpr ⟨(1 : Fin 2),hTrue ▸ hf⟩
  · intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    fin_cases j
    · exact mem_iUnion.mpr ⟨false,hFalse.symm ▸ hj⟩
    · exact mem_iUnion.mpr ⟨true,hTrue.symm ▸ hj⟩

end LeanGeometry.Ilmanen1995
