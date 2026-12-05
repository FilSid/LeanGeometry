module

public import LeanGeometry.Ilmanen1995.RegularBallClosedTriangleIncidence
public import LeanGeometry.Ilmanen1995.RegularBallNativeSphereMeasure

/-! # Gaussian curvature and the native boundary integral of a conforming cut -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal unitInterval

universe u

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1
local notation "Δ" => standardCoordinateTriangle

variable {M A : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

variable {EI EB : Type u} (mesh : C.ClosedSideIncidence EI EB)

include mesh in
omit [T2Space M] [BorelSpace M] [FiniteDimensional ℝ E] in
/-- Interior side labels of the actual finite triangle table are finite. -/
public theorem IndexedRegularBallCut.ClosedSideIncidence.finiteInteriorSide : Finite EI :=
  Finite.of_injective (fun e : EI ↦ mesh.sides.symm (.inl (e,0)))
    (fun _ _ h ↦ by
      have h' := mesh.sides.symm.injective h
      exact congrArg Prod.fst (Sum.inl.inj h'))

include mesh in
omit [T2Space M] [BorelSpace M] [FiniteDimensional ℝ E] in
/-- Boundary side labels of the actual finite triangle table are finite. -/
public theorem IndexedRegularBallCut.ClosedSideIncidence.finiteBoundarySide : Finite EB :=
  Finite.of_injective (fun e : EB ↦ mesh.sides.symm (.inr e))
    (fun _ _ h ↦ Sum.inr.inj (mesh.sides.symm.injective h))

/-- The actual native atlas formula on a conforming material cut.
Only the original immersion's third chart derivative and the genuine
endpoint bijection are used in addition to its actual side table. -/
public theorem IndexedRegularBallCut.integral_gaussianCurvature_add_nativeBoundary
    (hr : 0 ≤ r)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (tail : EB ≃ C.BoundaryVertex) :
    let _ : Finite EB := mesh.finiteBoundarySide C
    let _ := Fintype.ofFinite EB
    (∫ x in S.position ⁻¹' Metric.ball y r, S.gaussianCurvature x ∂S.area) +
      (∑ e : EB, ∫ s in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (S.position ∘ C.materialEdge (mesh.sides.symm (.inr e)))
          (planarImmersionPathConormal (S.position ∘ C.materialFace (mesh.sides.symm (.inr e)).1)
            (coordinateTriangleEdge (mesh.sides.symm (.inr e)).2)) s) =
      2 * Real.pi * ((Nat.card C.InteriorVertex : ℝ) + Nat.card C.BoundaryVertex -
        Nat.card EI - Nat.card EB + Nat.card C.Triangle) := by
  classical
  intro hFinite hEB
  let : Finite EI := mesh.finiteInteriorSide C
  let _ := Fintype.ofFinite EI
  have hTail (v : C.BoundaryVertex) : ∃! e, tail e = v :=
    ⟨tail.symm v,tail.apply_symm_apply v,fun _ h ↦ tail.injective (h.trans (tail.apply_symm_apply v).symm)⟩
  have h := C.integral_gaussianCurvature_add_edges hr hSmooth
    (C.vertex_incident_of_closedSides mesh) mesh.sides tail hTail mesh.paired
  simpa only [IndexedRegularBallCut.materialEdge,Nat.card_eq_fintype_card] using h

/-- Replace the native unpaired-side sum by its signed material
arclength integral. The curvature function is read from the actual
immersion on every open boundary arc. -/
public theorem IndexedRegularBallCut.integral_gaussianCurvature_add_sphereArclength
    (hr : 0 ≤ r)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (tail : EB ≃ C.BoundaryVertex)
    (kg : M → ℝ) (hkg : Measurable kg)
    (hRead : ∀ e t, t ∈ J° →
      let a := mesh.sides.symm (.inr e)
      kg (C.materialEdge a t) = geodesicCurvature (S.position ∘ C.materialEdge a)
        (planarImmersionPathConormal (S.position ∘ C.materialFace a.1) (coordinateTriangleEdge a.2)) t) :
    Integrable kg (C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e))) ∧
      (∫ x in S.position ⁻¹' Metric.ball y r, S.gaussianCurvature x ∂S.area) +
        (∫ x, kg x ∂(C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e)))) =
      2 * Real.pi * ((Nat.card C.InteriorVertex : ℝ) + Nat.card C.BoundaryVertex -
        Nat.card EI - Nat.card EB + Nat.card C.Triangle) := by
  classical
  let : Finite EB := mesh.finiteBoundarySide C
  let _ := Fintype.ofFinite EB
  obtain ⟨hIntegrable,hIntegral⟩ := C.integral_unpairedEdge_density_eq_slice
    (fun e ↦ mesh.sides.symm (.inr e)) (C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e))) rfl kg hkg hRead
  refine ⟨hIntegrable,?_⟩
  rw [← hIntegral]
  exact C.integral_gaussianCurvature_add_nativeBoundary mesh hr hSmooth tail

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
