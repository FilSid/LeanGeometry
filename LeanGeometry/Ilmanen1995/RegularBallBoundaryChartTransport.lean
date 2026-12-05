module

public import LeanGeometry.Ilmanen1995.MaterialHalfPlaneBoxConversion
public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedLiftedHalfStrip

/-! # Retaining the identical boundary visit from the full-length prefix -/

namespace LeanGeometry.Ilmanen1995

open Set Topology
open scoped ContDiff unitInterval

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

/-- The full prefix removes exactly the closed slits of the final face. -/
public theorem prefixClosedSlits_length_eq_closedFaceSlits :
    F.prefixClosedSlits f (F.cuts f).length = F.closedFaceSlits f := by
  refine (F.prefixClosedSlits_subset_closedFaceSlits f _).antisymm ?_
  intro x hx
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨d,d.isLt⟩,hd⟩

/-- A final visit transported to the full-length prefix has the identical
physical position, boundary membership, and local half-plane chart. -/
public theorem fullPrefixBoundaryVisit_transport
    (v : MaterialCutOpen (F.finalFace f)) :
    let vp : MaterialCutOpen (F.prefixFace f (F.cuts f).length) :=
      (F.prefixFace_length f).symm ▸ v
    vp.project.val = v.project.val ∧
      (vp ∈ MaterialCutOpen.boundary (F.prefixFace f (F.cuts f).length) ↔
        v ∈ MaterialCutOpen.boundary (F.finalFace f)) ∧
      (MaterialCutOpen.HasBoundaryHalfPlaneChart vp ↔ MaterialCutOpen.HasBoundaryHalfPlaneChart v) := by
  have transport {A B : Set M} (h : A = B) (x : MaterialCutOpen B) :
      let y : MaterialCutOpen A := h.symm ▸ x
      y.project.val = x.project.val ∧
        (y ∈ MaterialCutOpen.boundary A ↔ x ∈ MaterialCutOpen.boundary B) ∧
        (MaterialCutOpen.HasBoundaryHalfPlaneChart y ↔ MaterialCutOpen.HasBoundaryHalfPlaneChart x) := by
    subst B
    exact ⟨rfl,Iff.rfl,Iff.rfl⟩
  exact transport (F.prefixFace_length f) v

end MaterialFaceSlitFamily

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ProperImmersedSurfaceSlice M E}
  {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- A final visit on a singly active original score and away from the
closed slit carriers has its actual lifted half-plane chart. This uses
the chart at the identical visit of the full-length prefix. -/
public theorem hasBoundaryHalfPlaneChart_final_of_unmarked (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j)) (i : Option (Fin D.n))
    (hC2 : ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (v : MaterialCutOpen (F.finalFace f)) (hi : D.score i v.project.val = 0)
    (hOnly : ∀ k, k ≠ i → D.score k v.project.val ≠ 0)
    (hNo : v.project.val ∉ F.closedFaceSlits f) :
    MaterialCutOpen.HasBoundaryHalfPlaneChart v := by
  let depth := (F.cuts f).length
  let vp : MaterialCutOpen (F.prefixFace f depth) := (F.prefixFace_length f).symm ▸ v
  have hTransport := F.fullPrefixBoundaryVisit_transport f v
  have hp : vp.project.val = v.project.val := hTransport.1
  have hi' : D.score i vp.project.val = 0 := hp.symm ▸ hi
  have hOnly' : ∀ k, k ≠ i → D.score k vp.project.val ≠ 0 := hp.symm ▸ hOnly
  have hNo' : vp.project.val ∉ F.prefixClosedSlits f depth := by
    change vp.project.val ∉ F.prefixClosedSlits f (F.cuts f).length
    rw [F.prefixClosedSlits_length_eq_closedFaceSlits f, hp]
    exact hNo
  obtain ⟨e,hOrigin,hCenter,hBoundary,_,_⟩ :=
    D.exists_cutOpen_prefix_unmarked_halfStrip hr F f depth j hChart i hC2 vp hi' hOnly' hNo'
  have hVp : MaterialCutOpen.HasBoundaryHalfPlaneChart vp := by
    unfold MaterialCutOpen.HasBoundaryHalfPlaneChart
    exact ⟨e,hOrigin,hCenter,hBoundary⟩
  exact hTransport.2.2.mp hVp

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
