module

public import LeanGeometry.Ilmanen1995.TriangleTangentCones
public import LeanGeometry.Ilmanen1995.TriangulatedBoundary
import Mathlib.Tactic.FinCases

/-! # Actual vertex neighborhoods of a finite family of planar faces -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

/-- The physical position and neighborhood of each labeled vertex
of a planar triangle family. A corner labeled by `(i,j)` terminates
side `j`. At a boundary vertex the closed carrier occupies the
nonnegative side of a differentiable defining function. -/
public structure PlanarVertexNeighborhoods {T VI VB : Type*}
    (param : T → Plane → Plane) (vertex : T × Fin 3 → VI ⊕ VB) where
  position : VI ⊕ VB → Plane
  injective_position : Injective position
  position_corner : ∀ c : T × Fin 3,
    param c.1 (referenceTriangleCorner (c.2+1)) = position (vertex c)
  incident_corner : ∀ v i, position v ∈ param i '' Δ →
    ∃ k, param i (referenceTriangleCorner k) = position v
  interior_nhds : ∀ v : VI, (⋃ i, param i '' Δ) ∈ 𝓝 (position (Sum.inl v))
  boundary_nhds : ∀ v : VB,
    ∃ (g : Plane → ℝ) (ℓ : Plane →L[ℝ] ℝ),
      HasFDerivAt g ℓ (position (Sum.inr v)) ∧ g (position (Sum.inr v)) = 0 ∧ ℓ ≠ 0 ∧
      ∀ᶠ w in 𝓝 (position (Sum.inr v)), (w ∈ ⋃ i, param i '' Δ) ↔ 0 ≤ g w

private theorem referenceCorner_mem (k : Fin 3) : referenceTriangleCorner k ∈ Δ := by
  fin_cases k <;> norm_num [referenceTriangleCorner,standardCoordinateTriangle]

private theorem referenceCorner_injective : Injective referenceTriangleCorner := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [referenceTriangleCorner]

/-- Incident physical faces enumerate exactly the labeled corners
at the chosen vertex. The inverse is specified by the face index,
using injectivity of each actual face on the closed triangle. -/
public noncomputable def PlanarVertexNeighborhoods.incidentFaceEquiv
    {T VI VB : Type*} {param : T → Plane → Plane} {vertex : T × Fin 3 → VI ⊕ VB}
    (d : PlanarVertexNeighborhoods param vertex) (hInj : ∀ i, InjOn (param i) Δ)
    (v : VI ⊕ VB) (k : {i // d.position v ∈ param i '' Δ} → Fin 3)
    (hk : ∀ i, param i.val (referenceTriangleCorner (k i)) = d.position v) :
    {i // d.position v ∈ param i '' Δ} ≃ {c : T × Fin 3 // vertex c = v} := by
  let f (a : {i // d.position v ∈ param i '' Δ}) : {c : T × Fin 3 // vertex c = v} :=
    ⟨(a.val,k a - 1), d.injective_position (by
      rw [← d.position_corner, sub_add_cancel]
      exact hk a)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (congrArg (fun c : {c : T × Fin 3 // vertex c = v} ↦ c.val.1) he)
  · rintro ⟨⟨i,j⟩,hj⟩
    have hp : param i (referenceTriangleCorner (j+1)) = d.position v :=
      (d.position_corner (i,j)).trans (congrArg d.position hj)
    let a : {i // d.position v ∈ param i '' Δ} :=
      ⟨i,referenceTriangleCorner (j+1),referenceCorner_mem _, hp⟩
    have hki : k a = j+1 := referenceCorner_injective
      (hInj i (referenceCorner_mem _) (referenceCorner_mem _) ((hk a).trans hp.symm))
    exact ⟨a,Subtype.ext (by change (i,k a-1) = (i,j); rw [hki,add_sub_cancel_right])⟩

/-- The output corner terminates at the selected reference vertex
of the incident physical face. -/
public theorem PlanarVertexNeighborhoods.incidentFaceEquiv_corner
    {T VI VB : Type*} {param : T → Plane → Plane} {vertex : T × Fin 3 → VI ⊕ VB}
    (d : PlanarVertexNeighborhoods param vertex) (hInj : ∀ i, InjOn (param i) Δ)
    (v : VI ⊕ VB) (k : {i // d.position v ∈ param i '' Δ} → Fin 3)
    (hk : ∀ i, param i.val (referenceTriangleCorner (k i)) = d.position v)
    (a : {i // d.position v ∈ param i '' Δ}) :
    (d.incidentFaceEquiv hInj v k hk a).val.1 = a.val ∧
      (d.incidentFaceEquiv hInj v k hk a).val.2 + 1 = k a := by
  exact ⟨rfl,sub_add_cancel _ _⟩

end LeanGeometry.Ilmanen1995
