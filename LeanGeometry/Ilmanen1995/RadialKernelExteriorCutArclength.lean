module

public import LeanGeometry.Ilmanen1995.RadialKernelExteriorCoarea

/-! # Native arclength at the physical radius of the exterior kernel -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ENNReal unitInterval

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {M E A : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {R r u : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

/-- Apply the same measure comparison using the physical radius of an
existing native cut, which equals the normalized radius times the scale. -/
public theorem IndexedRegularBallCut.nativeBoundaryArclength_eq_radialKernel_at_radius
    (K : S.RadialCoareaKernel y R) (hR : 0 < R) (hu : 1 < u) (hr : r = R*u)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    {EI EB : Type*} (mesh : C.ClosedSideIncidence EI EB)
    (hCover : (⋃ e, C.materialEdge (mesh.sides.symm (.inr e)) '' J°) =
      (S.position ⁻¹' Metric.sphere y r) \ range C.cornerPoint) :
    C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e)) = K.physicalSlice u := by
  subst r
  exact C.nativeBoundaryArclength_eq_radialKernel_of_open_cover K hR hu hFull mesh hCover

/-- At unit scale the same exterior kernel used in the absorption
inequality supplies the native arclength appearing in Gauss–Bonnet.
This endpoint accepts the open-side cover returned by the actual
regular-ball curvature identity. -/
public theorem IndexedRegularBallCut.nativeBoundaryArclength_eq_exteriorSlice_of_open_cover
    (K : S.RadialCoareaKernel y 1) (hr : 1 < r)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    {EI EB : Type*} (mesh : C.ClosedSideIncidence EI EB)
    (hCover : (⋃ e, C.materialEdge (mesh.sides.symm (.inr e)) '' J°) =
      (S.position ⁻¹' Metric.sphere y r) \ range C.cornerPoint) :
    C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e)) = K.exteriorSlice r := by
  have h := C.nativeBoundaryArclength_eq_radialKernel_at_radius K zero_lt_one hr (one_mul r).symm
    hFull mesh hCover
  simpa [RadialCoareaKernel.physicalSlice,RadialCoareaKernel.exteriorSlice,hr] using h

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
