module

public import LeanGeometry.Ilmanen1995.MeshCollarSideGluing
public import LeanGeometry.Ilmanen1995.PeriodicChordCoreOrientation
import all LeanGeometry.Ilmanen1995.PeriodicChordBandBranches

/-! # Transport of the actual oriented core seam to Cartesian material coordinates -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set
open scoped ContDiff

local notation "Plane" => Schoenflies.Plane
local notation "Param" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1

/-- Write the same periodic collar in Cartesian material coordinates. -/
@[expose] public def cartesianPeriodicCollar (o : Plane ≃L[ℝ] Param)
    (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) : OpenPartialHomeomorph Param (Circle₁ × ℝ) :=
  o.symm.toHomeomorph.transOpenPartialHomeomorph d

public theorem cartesian_lineMap (o : Plane ≃L[ℝ] Param) (u v : Plane) (t : ℝ) :
    o (lineMap u v t) = lineMap (o u) (o v) t :=
  o.toLinearEquiv.toAffineEquiv.toAffineMap.apply_lineMap u v t

public theorem cartesianPeriodicCollar_apply (o : Plane ≃L[ℝ] Param)
    (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (u : Plane) :
    cartesianPeriodicCollar o d (o u) = d u := by
  change d (o.symm (o u)) = d u
  rw [o.symm_apply_apply]

private theorem cartesianPeriodicCollar_lift_apply (o : Plane ≃L[ℝ] Param)
    (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (a : ℝ) (u : Plane) :
    realPeriodicCollar (cartesianPeriodicCollar o d) a (o u) = realPeriodicCollar d a u := by
  change realPeriodicCollar d a (o.symm (o u)) = realPeriodicCollar d a u
  rw [o.symm_apply_apply]

private theorem cartesianPeriodicCollar_lift_source (o : Plane ≃L[ℝ] Param)
    (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (a : ℝ) (u : Plane) :
    o u ∈ (realPeriodicCollar (cartesianPeriodicCollar o d) a).source ↔
      u ∈ (realPeriodicCollar d a).source := by
  change o.symm (o u) ∈ (realPeriodicCollar d a).source ↔ _
  rw [o.symm_apply_apply]

public theorem cartesianPeriodicCollar_strip (o : Plane ≃L[ℝ] Param)
    (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (g : Circle₁ → ℝ) :
    collarGraphStrip (cartesianPeriodicCollar o d) g = o '' collarGraphStrip d g := by
  ext y
  obtain ⟨u,rfl⟩ := o.surjective y
  rw [o.injective.mem_set_image]
  change (o.symm (o u) ∈ d.source ∧ (d (o.symm (o u))).2 ∈ Icc (g (d (o.symm (o u))).1) 0) ↔ _
  rw [o.symm_apply_apply]
  rfl

public theorem cartesianPeriodicCollar_periodicBand (o : Plane ≃L[ℝ] Param)
    (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (u v : Plane) :
    periodicCollarChordBand (cartesianPeriodicCollar o d) (o u) (o v) =
      o ∘ periodicCollarChordBand d u v := by
  funext z
  rw [periodicCollarChordBand,← cartesian_lineMap,cartesianPeriodicCollar_apply]
  rfl

private theorem cartesianPeriodicCollar_reference_jacobian (o : Plane ≃L[ℝ] Param)
    (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) :
    orientedPlaneJacobian (ContinuousLinearEquiv.refl ℝ Param)
      (fun z : Param ↦ (cartesianPeriodicCollar o d).symm ((z.1 : Circle₁),z.2)) 0 =
    orientedPlaneJacobian o (fun z : Param ↦ d.symm ((z.1 : Circle₁),z.2)) 0 := rfl

/-- The actual core occurrence and positive collar occurrence traverse
exactly the same physical seam in opposite directions. The input core
occurrence is read by its unordered transported geometric endpoints.
Orientation of the traversal follows from which side of the core the
collar occupies. -/
public theorem cartesianPeriodicCollar_core_side_reverse
    (o : Plane ≃L[ℝ] Param)
    (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ d.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (d x).1 : ℂ))
      d.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (d x).2) d.source)
    (hInverse : ContDiffOn ℝ 1 (fun z : Param ↦ d.symm ((z.1 : Circle₁),z.2))
      {z : Param | ((z.1 : Circle₁),z.2) ∈ d.target})
    (a : ℝ) (u v : Plane)
    (hChord : MapsTo (lineMap u v) I (realPeriodicCollar d a).source)
    (hLong : ∀ t ∈ I, 0 < deriv (fun w ↦ (realPeriodicCollar d a (lineMap u v w)).1) t)
    (hDepth : ∀ t ∈ I, (realPeriodicCollar d a (lineMap u v t)).2 < 0)
    (hFiber : ∀ t ∈ I, {(realPeriodicCollar d a (lineMap u v t)).1} ×ˢ
      Icc (realPeriodicCollar d a (lineMap u v t)).2 0 ⊆ (realPeriodicCollar d a).target)
    (hGraph : ∀ t ∈ I, (d (lineMap u v t)).2 = g (d (lineMap u v t)).1)
    (K : SimplicialComplex ℝ Plane) [DecidableEq Param]
    (hCore : K.space ∩ collarGraphStrip d g = range (fun θ ↦ d.symm (θ,g θ)))
    (s : PlanarMeshFace (transportMeshToCartesian o K) × Fin 3)
    (hEndpoints : planarMeshSideEndpoints (transportMeshToCartesian o K) s = {o u,o v}) :
    let F := orientPeriodicCollarChart o d (periodicCollarChordBand d u v)
    let i := (periodicCollarOrientationSidePerm o d).symm 0
    EqOn (o ∘ F ∘ coordinateTriangleEdge i)
      (fun t ↦ planarMeshSidePath (transportMeshToCartesian o K) s (1-t)) I := by
  intro F i
  let J := transportMeshToCartesian o K
  let D := cartesianPeriodicCollar o d
  let idC := ContinuousLinearEquiv.refl ℝ Param
  let L : ℝ → Param := lineMap (o u) (o v)
  have hL (t : ℝ) : L t = o (lineMap u v t) := (cartesian_lineMap o u v t).symm
  have hLift (t : ℝ) : realPeriodicCollar D a (L t) = realPeriodicCollar d a (lineMap u v t) := by
    rw [hL]
    exact cartesianPeriodicCollar_lift_apply o d a _
  have hCh : MapsTo L I (realPeriodicCollar D a).source := by
    intro t ht
    rw [hL]
    exact (cartesianPeriodicCollar_lift_source o d a _).mpr (hChord ht)
  have hLo : ∀ t ∈ I, 0 < deriv (fun w ↦ (realPeriodicCollar D a (L w)).1) t := by
    intro t ht
    simp only [hLift, hLong t ht]
  have hDepth' : ∀ t ∈ I, (realPeriodicCollar D a (L t)).2 < 0 := by
    simpa only [hLift] using hDepth
  have hFiber' : ∀ t ∈ I, {(realPeriodicCollar D a (L t)).1} ×ˢ
      Icc (realPeriodicCollar D a (L t)).2 0 ⊆ (realPeriodicCollar D a).target := by
    intro t ht
    rw [hLift]
    exact hFiber t ht
  have hGraph' : ∀ t ∈ I, (D (L t)).2 = g (D (L t)).1 := by
    intro t ht
    rw [hL,cartesianPeriodicCollar_apply]
    exact hGraph t ht
  have hAng : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (D x).1 : ℂ))
      D.source :=
    hAngle.comp o.symm.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hH : ContDiffOn ℝ 1 (fun x ↦ (D x).2) D.source :=
    hHeight.comp o.symm.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hInv : ContDiffOn ℝ 1 (fun z : Param ↦ D.symm ((z.1 : Circle₁),z.2))
      {z : Param | ((z.1 : Circle₁),z.2) ∈ D.target} :=
    o.contDiff.comp_contDiffOn hInverse
  have hCore' : J.space ∩ collarGraphStrip D g = range (fun θ ↦ D.symm (θ,g θ)) := by
    change (transportMeshToCartesian o K).space ∩ collarGraphStrip (cartesianPeriodicCollar o d) g = _
    rw [transportMeshToCartesian_space,cartesianPeriodicCollar_strip,← image_inter o.injective,hCore,
      ← range_comp']
    rfl
  have hE : ({o u,o v} : Finset Param) ∈ J.faces := hEndpoints ▸
    (planarMeshSideEndpoints_mem_faces_card_two J s).1
  have hRead := oriented_periodicCollarChordBand_reverse_native_mesh_edge D g hR hTarget
    hNeg hAng hH hInv a (o u) (o v) hCh hLo hDepth' hFiber' hGraph'
    J hE s.1.property.1 hCore' (planarMeshPositiveVertices J s.1)
    (planarMeshPositiveVertices_cross_pos J s.1) s.2 hEndpoints.symm
  have hPerm : periodicCollarOrientationSidePerm idC D = periodicCollarOrientationSidePerm o d := by
    rfl
  have hChart :
      orientPeriodicCollarChart idC D (periodicCollarChordBand D (o u) (o v)) = o ∘ F := by
    simp only [orientPeriodicCollarChart,idC,D,cartesianPeriodicCollar_reference_jacobian,
      cartesianPeriodicCollar_periodicBand,F]
    split <;> rfl
  change EqOn
    (orientPeriodicCollarChart idC D (periodicCollarChordBand D (o u) (o v)) ∘
      coordinateTriangleEdge ((periodicCollarOrientationSidePerm idC D).symm 0)) _ I at hRead
  rw [hChart,hPerm] at hRead
  exact hRead

end LeanGeometry.Ilmanen1995
