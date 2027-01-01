module

import LeanGeometry.Topology.CoordinatePartitionPreimage
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchPartition
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Set Function

namespace Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "V" => (Fin m → ℂ)

variable {d : Submodule ℂ (Fin (m + 1) → ℂ)} {B : d ≃L[ℂ] (Fin m → ℂ)}
    (S : C.BranchPieces d B)

example (T : C.BranchPartition d)
    (hd : letI := C.finite
      d ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    let π := fun p : V ↦ C.proj (B.symm p : E)
    let Z := ⋃ i, S.piece i
    let U := fun i ↦ (T.chart i).chart.source
    let W := fun i ↦ (fun p ↦ ((T.coord i).symm p : E)) ⁻¹' (T.chart i).U
    let ι := fun i p ↦ (T.chart i).chart.symm ((T.coord i).symm p : E)
    let L := fun i ↦ invFunOn (ι i) (W i)
    let A := fun i ↦ (Z ∩ π ⁻¹' U i) ∩ (L i ∘ π) ⁻¹' T.piece i
    Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Z := by
  intro π Z U W ι L A
  have h := S.bijOn hd
  rw [C.branch_inter_iUnion_chart_source d hd] at h
  have hπ : MapsTo π Z (C.branch d) := fun _ hp ↦ (h.mapsTo hp).1
  have hb (i : ℕ) : BijOn (ι i) (W i) (C.branch d ∩ U i) :=
    (T.chart i).bijOn_chart_symm_branch (T.coord i) hd
  have hL (i : ℕ) : BijOn (L i) (C.branch d ∩ U i) (W i) :=
    (hb i).invOn_invFunOn.symm.bijOn (hb i).surjOn.mapsTo_invFunOn (hb i).mapsTo
  have hi (i : ℕ) : LeftInvOn (ι i) (L i) (C.branch d ∩ U i) :=
    (hb i).invOn_invFunOn.2
  have hc : π '' Z ⊆ ⋃ i, ι i '' T.piece i := h.mapsTo.image_subset.trans T.cover.ge
  exact disjoint_partition_of_inv_image hπ hL hi (fun i _ hp ↦ T.mem i _ hp) T.disjoint hc

end Kahler.IsPositiveForm.CircleQuotientChart

assert_no_sorry disjoint_partition_of_inv_image

end LeanGeometry
