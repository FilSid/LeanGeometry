module

public import LeanGeometry.Ilmanen1995.RadialKernelRegularity
public import LeanGeometry.Ilmanen1995.RegularBallNormalizedArclength
public import LeanGeometry.Ilmanen1995.RegularBallSphereOpenBoundaryPartition

/-! # One genuine coarea kernel and the arclength of its selected mesh -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ENNReal unitInterval

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1
local notation "Half" => Ico (0 : ℝ) 1

variable {M E A : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {R u : ℝ}

omit [BorelSpace M] in
/-- The physical-length version of the common normalized kernel. -/
@[expose] public noncomputable def RadialCoareaKernel.physicalSlice
    (K : S.RadialCoareaKernel y R) (u : ℝ) : Measure M := ENNReal.ofReal R • K.slice u

variable {D : RegularBallCoordinateArrangement S y (R*u)}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y (R*u) \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

/-- The kernel slice of a regular level is the native boundary
arclength of any of its actual disjoint open-side partitions. -/
public theorem IndexedRegularBallCut.nativeBoundaryArclength_eq_radialKernel
    (K : S.RadialCoareaKernel y R) (hR : 0 < R) (hu : 1 < u)
    (hFull : S.position ⁻¹' Metric.sphere y (R*u) ⊆ ⋃ j, (K.chart j).source)
    {EB : Type*} [Countable EB] (side : EB → C.Triangle × Fin 3)
    (hLevel : ∀ i, MapsTo (C.materialEdge (side i)) J° (S.position ⁻¹' Metric.sphere y (R*u)))
    (hDisj : Pairwise (Disjoint on fun i ↦ C.materialEdge (side i) '' J°))
    (N : Set M) (hN : N.Countable)
    (hCover : (S.position ⁻¹' Metric.sphere y (R*u)) \ N ⊆ ⋃ i, C.materialEdge (side i) '' J°) :
    C.nativeBoundaryArclength side = K.physicalSlice u := by
  let ρ (x : M) := ‖S.position x-y‖ / R
  have hρ : ρ ⁻¹' {u} = S.position ⁻¹' Metric.sphere y (R*u) := by
    ext x
    change ‖S.position x-y‖ / R = u ↔ dist (S.position x) y = R*u
    rw [dist_eq_norm,div_eq_iff hR.ne',mul_comm u R]
  have hF := S.radialSmoothCoordinate_fiber_eq_materialSphere y hR hu
  have hSupp : (K.slice u).restrict (ρ ⁻¹' {u}) = K.slice u := by
    rw [hρ,← hF,K.slice_support]
  exact C.nativeBoundaryArclength_eq_scaled_normalizedSlice side hR hu K.chart K.inverse K.slice
    K.inverse_measurable K.inverse_read K.first_read K.normalized_immersion K.to_product hSupp
    (fun j ↦ K.slice_chart j u) (hρ.symm ▸ hFull) hLevel hDisj N hN hCover

/-- Specialize the same measure comparison to the actual unpaired
sides of the conforming closed mesh. Its unique half-open rank readout
supplies the arc partition and removes the finite vertex set. -/
public theorem IndexedRegularBallCut.nativeBoundaryArclength_eq_radialKernel_of_readout
    (K : S.RadialCoareaKernel y R) (hR : 0 < R) (hu : 1 < u)
    (hFull : S.position ⁻¹' Metric.sphere y (R*u) ⊆ ⋃ j, (K.chart j).source)
    {EI EB : Type*} (mesh : C.ClosedSideIncidence EI EB) (read : EB → I → M)
    (hRead : ∀ e : EB, ∃ rev : Bool, ∀ t : I,
      let a := mesh.sides.symm (.inr e)
      C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val = read e (shoreParameter rev t))
    (hCover : (⋃ e, range (read e)) = S.position ⁻¹' Metric.sphere y (R*u))
    (hRanks : Injective (fun q : EB × Half ↦
      read q.1 ⟨q.2.val,q.2.property.1,q.2.property.2.le⟩)) :
    C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e)) = K.physicalSlice u := by
  let : Finite EB := Finite.of_injective
    (fun e ↦ mesh.sides.symm (.inr e)) (mesh.sides.symm.injective.comp Sum.inr_injective)
  obtain ⟨hLevel,hDisjoint,hN,hEq⟩ :=
    C.sphereOpenBoundary_materialEdge_partition_of_readout mesh read hRead hCover hRanks
  exact C.nativeBoundaryArclength_eq_radialKernel K hR hu hFull
    (fun e ↦ mesh.sides.symm (.inr e)) hLevel hDisjoint (range C.cornerPoint) hN hEq.symm.subset

/-- The curvature identity already supplies this exact open-side
cover. Closed side incidence alone proves the required disjointness
of the native open sphere arcs. -/
public theorem IndexedRegularBallCut.nativeBoundaryArclength_eq_radialKernel_of_open_cover
    (K : S.RadialCoareaKernel y R) (hR : 0 < R) (hu : 1 < u)
    (hFull : S.position ⁻¹' Metric.sphere y (R*u) ⊆ ⋃ j, (K.chart j).source)
    {EI EB : Type*} (mesh : C.ClosedSideIncidence EI EB)
    (hCover : (⋃ e, C.materialEdge (mesh.sides.symm (.inr e)) '' J°) =
      (S.position ⁻¹' Metric.sphere y (R*u)) \ range C.cornerPoint) :
    C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e)) = K.physicalSlice u := by
  let : Finite EB := Finite.of_injective
    (fun e ↦ mesh.sides.symm (.inr e)) (mesh.sides.symm.injective.comp Sum.inr_injective)
  let a (e : EB) := mesh.sides.symm (.inr e)
  have hLev (e : EB) : MapsTo (C.materialEdge (a e)) J° (S.position ⁻¹' Metric.sphere y (R*u)) :=
    fun t ht ↦ mesh.boundary e ⟨t,ht.1.le,ht.2.le⟩
  have hDisj : Pairwise (Disjoint on fun e ↦ C.materialEdge (a e) '' J°) := by
    intro e f hne
    apply disjoint_left.mpr
    rintro x ⟨t,ht,htx⟩ ⟨s,hs,hsx⟩
    have heq := htx.trans hsx.symm
    have hTri : (a f).1 = (a e).1 :=
      C.triangle_eq_of_mem_openSphereSide (a e) ht (hLev e ht) (a f).1
        (coordinateTriangleEdge_mem _ (Ioo_subset_Icc_self hs)) heq.symm
    have hPaths : coordinateTriangleEdge (a e).2 t = coordinateTriangleEdge (a f).2 s := by
      refine C.materialFace_injOn (a e).1 (coordinateTriangleEdge_mem _ (Ioo_subset_Icc_self ht))
        (coordinateTriangleEdge_mem _ (Ioo_subset_Icc_self hs)) ?_
      calc
        C.materialFace (a e).1 (coordinateTriangleEdge (a e).2 t) =
          C.materialFace (a f).1 (coordinateTriangleEdge (a f).2 s) := heq
        _ = C.materialFace (a e).1 (coordinateTriangleEdge (a f).2 s) := by rw [hTri]
    have hSide : (a e).2 = (a f).2 := (strictSide_eq_iff ht).mp hPaths |>.1
    have hLabel : a e = a f := Prod.ext hTri.symm hSide
    exact hne (Sum.inr.inj (mesh.sides.symm.injective hLabel))
  exact C.nativeBoundaryArclength_eq_radialKernel K hR hu hFull a hLev hDisj
    (range C.cornerPoint) (finite_range _).countable hCover.symm.subset

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
