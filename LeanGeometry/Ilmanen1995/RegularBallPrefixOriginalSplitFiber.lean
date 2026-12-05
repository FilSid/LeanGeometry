module

public import LeanGeometry.Ilmanen1995.MaterialPrefixSpliceShoreGerms
public import LeanGeometry.Ilmanen1995.MaterialPrefixFaceFrontier
import LeanGeometry.Ilmanen1995.MaterialBoundaryOccurrenceHomeomorph

/-! # The actual two-to-one comparison at an original-frontier slit endpoint -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Set
open scoped ContDiff

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- At an original-frontier attachment, precisely two fine boundary
visits lie over the actual slit endpoint and precisely one coarse visit
lies over it. Every material comparison preserving projection, including
the canonical forget-cuts map, sends both fine visits to that old visit. -/
public theorem exists_prefixOriginal_split_boundary_fiber
    (hr : 0 ≤ r) (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (k : Fin (F.cuts f).length) {z w : ℂ}
    (hDir : (z,w) = (F.cuts f)[k.val] ∨ (w,z) = (F.cuts f)[k.val])
    (hGraph : (F.chart f).symm z ∈ D.graph) :
    let x := (F.chart f).symm z
    let A := F.prefixFace f k.val
    let B := F.prefixFace f (k.val+1)
    ∃ (coarse : ↥(MaterialCutOpen.boundary A))
      (fine : Bool ≃ {v : ↥(MaterialCutOpen.boundary B) // v.val.project.val = x}),
      coarse.val.project.val = x ∧
      (∀ v : ↥(MaterialCutOpen.boundary A), v.val.project.val = x → v = coarse) ∧
      (∀ (q : MaterialCutOpen B → MaterialCutOpen A),
        (∀ p, (q p).project.val = p.project.val) → ∀ s, q (fine s).val.val = coarse.val) := by
  intro x A B
  obtain ⟨e, δ, P, Q, hδ, hx, hZero, hTarget, hPW, hQW, hSub, hOld, hNew, hExclusive, hBoth,
    ⟨coarse, hCoarse, hUnique⟩⟩ :=
    D.exists_original_frontier_prefixSplice_shore_banks hr hC2 F f j hChart hMin k hDir hGraph
  change ↥(MaterialCutOpen.boundary A) at coarse
  change coarse.val.project.val = x at hCoarse
  have hB : B = A \ F.path ⟨f,k⟩ '' Icc (0 : ℝ) 1 := F.prefixFace_succ_eq_sdiff f k
  have Q' : MaterialCenteredBankFamily B x Bool := hB.symm ▸ Q
  have hxB : x ∈ closure B := by
    have hInside : Q'.banks.bank false ⊆ B :=
      (subset_iUnion Q'.banks.bank false).trans (Q'.banks.union_bank.symm ▸ inter_subset_right)
    exact closure_mono hInside (Q'.approaches false)
  have hxFront : x ∈ frontier B := by
    refine ⟨hxB, fun h ↦ ?_⟩
    have hi : x ∈ interior A := interior_mono (hB ▸ sdiff_subset) h
    exact coarse.property.2 (hCoarse ▸ hi)
  let fine := MaterialCutOpen.boundaryFiberEquivBank hxFront Q'
  refine ⟨coarse, fine, hCoarse, hUnique, ?_⟩
  intro q hProj s
  let v := (fine s).val
  have he : (q v.val).project.val = x := (hProj _).trans (fine s).property
  have hxA : x ∈ frontier A := by
    rw [← hCoarse]
    exact coarse.property
  let u : ↥(MaterialCutOpen.boundary A) := ⟨q v.val, show (q v.val).project.val ∈ frontier A by
    rw [he]
    exact hxA⟩
  exact congrArg Subtype.val (hUnique u he)

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
