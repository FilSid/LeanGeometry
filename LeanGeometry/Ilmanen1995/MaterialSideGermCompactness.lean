module

public import Mathlib.Topology.Maps.Proper.Basic

/-! # Finite local side neighborhoods and compactness of a projection

A local family covers the entire lift of a physical window. Each lifted
side can be shrunk at its own representative by restricting the physical
window. Finiteness makes these restrictions simultaneous at a fiber.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Set
open scoped Topology

universe u v w

variable {E : Type u} {K : Type v} [TopologicalSpace E] [TopologicalSpace K]

/-- Local lifted sides over one point. A side need not project onto the
whole window, so this allows branches to meet along a slit or at a corner. -/
public structure MaterialSideGermNeighborhood (π : E → K) (x : K) (ι : Type w) where
  window : Set K
  isOpen_window : IsOpen window
  mem_window : x ∈ window
  lift : ι → Set E
  center : ι → E
  project_center : ∀ i, π (center i) = x
  cover : π ⁻¹' window ⊆ ⋃ i, lift i
  shrink : ∀ i U, IsOpen U → center i ∈ U →
    ∃ V : Set K, IsOpen V ∧ x ∈ V ∧ lift i ∩ π ⁻¹' V ⊆ U

variable {π : E → K} {x : K} {ι : Type w}

/-- Restricting to one common physical neighborhood makes every branch
lie in any given open set that already contains the full central fiber. -/
public theorem MaterialSideGermNeighborhood.exists_window_preimage_subset
    [Finite ι] (B : MaterialSideGermNeighborhood π x ι) {U : Set E}
    (hU : IsOpen U) (hFiber : π ⁻¹' {x} ⊆ U) :
    ∃ V : Set K, IsOpen V ∧ x ∈ V ∧ π ⁻¹' V ⊆ U := by
  classical
  have hCenter (i : ι) : B.center i ∈ U := hFiber (B.project_center i)
  choose V hOpen hMem hShrink using fun i ↦ B.shrink i U hU (hCenter i)
  refine ⟨B.window ∩ ⋂ i, V i, B.isOpen_window.inter (isOpen_iInter_of_finite hOpen),
    ⟨B.mem_window, mem_iInter.mpr hMem⟩, ?_⟩
  rintro z ⟨hzWindow, hzInter⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (B.cover hzWindow)
  exact hShrink i ⟨hi, mem_iInter.mp hzInter i⟩

/-- Over its central point, a lifted side has no point besides its
representative. Thus the representatives read out the entire fiber. -/
public theorem MaterialSideGermNeighborhood.fiber_eq_range_centers
    [T1Space E] (B : MaterialSideGermNeighborhood π x ι) :
    π ⁻¹' {x} = range B.center := by
  refine subset_antisymm ?_ (fun _ ⟨i, hi⟩ ↦ hi ▸ B.project_center i)
  intro z hz
  have hzEq : π z = x := hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (B.cover (show π z ∈ B.window from hzEq.symm ▸ B.mem_window))
  refine ⟨i, ?_⟩
  by_contra! hne
  have hU : IsOpen ({z}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  have hc : B.center i ∈ ({z}ᶜ : Set E) := hne
  obtain ⟨V, _, hxV, hsub⟩ := B.shrink i _ hU hc
  exact hsub ⟨hi, show π z ∈ V from hzEq.symm ▸ hxV⟩ rfl

/-- In a T₁ lifted space, the labels of a finite local bank family give
a finite fiber with no separate cardinality hypothesis. -/
public theorem MaterialSideGermNeighborhood.finite_fiber
    [T1Space E] [Finite ι] (B : MaterialSideGermNeighborhood π x ι) :
    (π ⁻¹' {x}).Finite := by
  rw [B.fiber_eq_range_centers]
  exact finite_range B.center

/-- A projection with such a finite family over every physical point sends
closed sets to closed sets. -/
public theorem isClosedMap_of_finite_sideGermNeighborhoods (π : E → K)
    (hLocal : ∀ x, ∃ ι : Type w, Finite ι ∧ Nonempty (MaterialSideGermNeighborhood π x ι)) :
    IsClosedMap π := by
  apply isClosedMap_iff_kernImage.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨ι, hι, ⟨B⟩⟩ := hLocal x
  let := hι
  obtain ⟨V, hV, hxV, hVU⟩ := B.exists_window_preimage_subset hU
    (fun _ hz ↦ hx hz)
  refine mem_of_superset (hV.mem_nhds hxV) ?_
  intro y hy z hz
  exact hVU (show π z ∈ V from hz.symm ▸ hy)

/-- Continuous projection with finite fibers and finite local lifted
sides is proper. This also controls preimages of compact subregions. -/
public theorem isProperMap_of_finite_sideGermNeighborhoods (π : E → K)
    (hπ : Continuous π) (hFiber : ∀ x, (π ⁻¹' {x}).Finite)
    (hLocal : ∀ x, ∃ ι : Type w, Finite ι ∧ Nonempty (MaterialSideGermNeighborhood π x ι)) :
    IsProperMap π :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hπ, isClosedMap_of_finite_sideGermNeighborhoods π hLocal, fun x ↦ (hFiber x).isCompact⟩

/-- Over a compact base the entire space of lifted sides is compact. -/
public theorem compactSpace_of_finite_sideGermNeighborhoods [CompactSpace K] (π : E → K)
    (hπ : Continuous π) (hFiber : ∀ x, (π ⁻¹' {x}).Finite)
    (hLocal : ∀ x, ∃ ι : Type w, Finite ι ∧ Nonempty (MaterialSideGermNeighborhood π x ι)) :
    CompactSpace E := by
  have hProper := isProperMap_of_finite_sideGermNeighborhoods π hπ hFiber hLocal
  exact ⟨by simpa only [preimage_univ] using hProper.isCompact_preimage isCompact_univ⟩

end LeanGeometry.Ilmanen1995
