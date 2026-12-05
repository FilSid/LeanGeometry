module

public import LeanGeometry.Ilmanen1995.RegularBallSphereCurvatureReadout

/-! # Native arclength and signed curvature of the spherical mesh boundary -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function MeasureTheory Set
open scoped BigOperators ENNReal unitInterval

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {M E A : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

omit [T2Space M] [BorelSpace M] [FiniteDimensional ℝ E] in
/-- Induced arclength on the native open boundary sides. The closed
endpoints have zero length. The measure is on the original material
surface and retains separate material sheets. -/
@[expose] public noncomputable def IndexedRegularBallCut.nativeBoundaryArclength
    {EB : Type*} (side : EB → C.Triangle × Fin 3) : Measure M :=
  Measure.sum fun e ↦ ((volume.restrict J°).withDensity
    (fun s ↦ ENNReal.ofReal ‖deriv (S.position ∘ C.materialEdge (side e)) s‖)).map
      (C.materialEdge (side e))

/-- The unpaired edge sum in Gauss–Bonnet is the integral of an actual
measurable geodesic curvature against induced native boundary length. -/
public theorem IndexedRegularBallCut.exists_nativeBoundaryCurvatureIntegral
    {EB : Type*} [Fintype EB] (side : EB → C.Triangle × Fin 3)
    (hDisj : Pairwise (Disjoint on fun i ↦ C.materialEdge (side i) '' J°)) :
    ∃ kg : M → ℝ, Measurable kg ∧ Integrable kg (C.nativeBoundaryArclength side) ∧
      (∀ e t, t ∈ J° → kg (C.materialEdge (side e) t) =
        geodesicCurvature (S.position ∘ C.materialEdge (side e))
          (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
            (coordinateTriangleEdge (side e).2)) t) ∧
      (∑ e, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (S.position ∘ C.materialEdge (side e))
        (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
          (coordinateTriangleEdge (side e).2)) t) =
            ∫ x, kg x ∂C.nativeBoundaryArclength side := by
  obtain ⟨kg,hkg,hRead,_⟩ := C.exists_measurable_unpairedEdge_curvature side hDisj
  obtain ⟨hInt,hEq⟩ := C.integral_unpairedEdge_density_eq_slice side (C.nativeBoundaryArclength side)
    rfl kg hkg hRead
  exact ⟨kg,hkg,hInt,hRead,hEq⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
