module

public import LeanGeometry.Ilmanen1995.Theorem1BranchedShrinker
import all LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! # Closure and frontier of the open material cuts

For the smooth-boundary assertion in Ilmanen (1995), Theorem 1(iii),
p. 21, identify the closure in the original manifold. Density at the
boundary follows directly from the half-space charts.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]

/-- The compact subsurface is exactly the closure of its manifold interior. -/
public theorem CompactSmoothSubsurface.closure_sdiff_ambientBoundary
    (P : CompactSmoothSubsurface M ∞) :
    closure (P.carrier \ P.ambientBoundary) = P.carrier := by
  refine Subset.antisymm (closure_minimal sdiff_subset P.isCompact_carrier.isClosed) ?_
  let := P.atlas
  let : IsManifold (𝓡∂ 2) ∞ P.carrier := P.isManifold_carrier
  intro y hy
  let x : P.carrier := ⟨y, hy⟩
  let e := extChartAt (𝓡∂ 2) x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have ht := e.map_source hx
  have hd : x ∈ closure ((𝓡∂ 2).interior P.carrier) := by
    have hc : e x ∈ closure (interior e.target) := extChartAt_target_subset_closure_interior ht
    have hi : MapsTo e.symm (interior e.target) ((𝓡∂ 2).interior P.carrier) := by
      intro w hw
      have hw' := e.map_target (interior_subset hw)
      apply ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas (EuclideanHalfSpace 2) x) (x := e.symm w)
        (by simpa only [e, extChartAt_source] using hw')).mpr
      change e (e.symm w) ∈ interior e.target
      rwa [e.right_inv (interior_subset hw)]
    have hp := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) x).continuousWithinAt.mem_closure hc hi
    change e.symm (e x) ∈ _ at hp
    rwa [e.left_inv hx] at hp
  apply (continuous_subtype_val.continuousWithinAt.mem_closure hd)
  intro w hw
  refine ⟨w.property, ?_⟩
  rintro ⟨z, hz, heq⟩
  have heq' : z = w := Subtype.ext heq
  subst z
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint w).mp hw hz

/-- For an open part of a compact smooth subsurface, the ambient frontier
is the image of the manifold boundary. -/
public theorem CompactSmoothSubsurface.frontier_sdiff_ambientBoundary
    (P : CompactSmoothSubsurface M ∞) (ho : IsOpen (P.carrier \ P.ambientBoundary)) :
    frontier (P.carrier \ P.ambientBoundary) = P.ambientBoundary := by
  rw [frontier, P.closure_sdiff_ambientBoundary, ho.interior_eq]
  have hb : P.ambientBoundary ⊆ P.carrier := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  exact sdiff_sdiff_cancel_left hb

/-- On the sequence of Theorem 1(iii), the closure and frontier in the
original parameter surface agree with the compact cut and its manifold
boundary. Each diffeomorphism uses the open part of that very cut. -/
public theorem HasBranchedShrinkerCuts.exists_cuts_with_frontier
    {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {ν : ℝ → Measure E} {Q : Set E} {θ : E → ℝ} {G : ℕ}
    {H : ℕ → M → E} {f : X → E} (h : HasBranchedShrinkerCuts ν Q θ G H f) :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
      ∀ n, let Y := H n ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))
        IsOpen Y ∧ closure Y = (K n).carrier ∧ frontier Y = (K n).ambientBoundary ∧
        OpenPartsDiffeomorphic (f ⁻¹' (ball 0 (R n) \ Q)) Y := by
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨cap, R, r, K, hcap, hseq, hcomp⟩ := h.cuts
  refine ⟨cap, R, r, K, hcap, hseq, ?_⟩
  intro n Y
  have ho := (hcomp n).choose_spec.choose
  unfold Y
  rw [← hseq.open_part]
  exact ⟨ho, (K n).closure_sdiff_ambientBoundary,
    (K n).frontier_sdiff_ambientBoundary ho, hcomp n⟩

end LeanGeometry.Ilmanen1995
