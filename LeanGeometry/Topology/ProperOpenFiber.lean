module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Analysis.Convex.LocalToGlobal

/-! # Connected inverse images under proper open maps

For a proper open map into a finite-dimensional real normed space, local
preconnectedness of the slices in an open cover suffices. Restricting each
patch to a small ball in the image gives a convexity chart, so the
local-to-global theorem of Condevaux–Dazord–Molino and Hilgert–Neeb–Plank
applies. A connected nonempty source then gives connected fibers over the
whole target.
-/

public section
namespace LeanGeometry

open Function Metric Set Topology

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty source and a preconnected target suffice for surjectivity
of a map that is both closed and open. -/
theorem surjective_of_isClosedMap_isOpenMap [Nonempty X] [PreconnectedSpace Y]
    {f : X → Y} (hc : IsClosedMap f) (ho : IsOpenMap f) : Surjective f :=
  range_eq_univ.mp (IsClopen.eq_univ ⟨hc.isClosed_range, ho.isOpen_range⟩ (range_nonempty f))

/-- For a proper open map from a preconnected Hausdorff space into a
finite-dimensional vector space, an open cover on which every fiber
slice is preconnected gives preconnected inverse images of all
preconnected sets. The cover need not consist of product charts. -/
theorem isPreconnected_preimage_of_proper_open [T2Space X] [PreconnectedSpace X]
    {f : X → E} (hf : IsProperMap f) (ho : IsOpenMap f)
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsOpen U ∧ ∀ y, IsPreconnected (U ∩ f ⁻¹' {y}))
    {S : Set E} (hS : IsPreconnected S) : IsPreconnected (f ⁻¹' S) := by
  rcases isEmpty_or_nonempty X with h | h
  · exact Set.Subsingleton.isPreconnected Set.subsingleton_of_subsingleton
  have hsurj := surjective_of_isClosedMap_isOpenMap hf.isClosedMap ho
  have hchart (x : X) : ∃ U, x ∈ U ∧ TauCeti.IsConvexChart f U := by
    obtain ⟨U, hx, hU, hslice⟩ := hloc x
    obtain ⟨ε, hε, hc⟩ := TauCeti.exists_isConvexChart_inter_preimage_ball hf.continuous hU
      (convex_univ : Convex ℝ (univ : Set E)) (subset_univ _)
      (fun W _ hW p hp ↦ mem_nhdsWithin_of_mem_nhds
        ((ho W hW).mem_nhds (mem_image_of_mem f hp))) hslice hx
    exact ⟨U ∩ f ⁻¹' ball (f x) ε, ⟨hx, mem_ball_self hε⟩, hc⟩
  have hfull : TauCeti.IsConvexChart f univ := by
    refine ⟨isOpen_univ, ?_, fun W _ hW p hp ↦ mem_nhdsWithin_of_mem_nhds
      ((ho W hW).mem_nhds (mem_image_of_mem f hp)), fun v ↦ ?_⟩
    · rw [image_univ, range_eq_univ.mpr hsurj]
      exact convex_univ
    · rw [univ_inter]
      exact hf.isPreconnected_preimage_singleton_of_isConvexChart hchart v
  rw [← univ_inter (f ⁻¹' S)]
  apply hfull.isPreconnected_inter_preimage hS
  rw [image_univ, range_eq_univ.mpr hsurj]
  exact subset_univ _

end LeanGeometry
