module

public import LeanGeometry.Analysis.MomentConvexChartTransport
public import TauCeti.Analysis.Convex.LocalToGlobal
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Convex.Function

/-! # Levels of linear components of a proper, locally convex map

The local convexity principle applies on the domain and on every proper
cover. The level of one component is the inverse image of an affine
section of the convex range. The full map need not be a submersion.
-/

public section
namespace LeanGeometry

open Function Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed map with preconnected fibers pulls back preconnected subsets
of its range to preconnected sets. -/
theorem isPreconnected_preimage_of_isClosedMap {f : X → Y} (hf : IsClosedMap f)
    (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) {S : Set Y} (hS : IsPreconnected S)
    (hsub : S ⊆ range f) : IsPreconnected (f ⁻¹' S) := by
  refine isPreconnected_closed_iff.mpr ?_
  intro U V hU hV hc hu hv
  have hcov : S ⊆ f '' U ∪ f '' V := by
    rw [← image_union]
    exact (image_preimage_eq_of_subset hsub).symm.subset.trans (image_mono hc)
  obtain ⟨x, hx, hxU⟩ := hu
  obtain ⟨y, hy, hyV⟩ := hv
  obtain ⟨s, hs, ⟨a, ha, rfl⟩, b, hb, he⟩ :=
    isPreconnected_closed_iff.mp hS _ _ (hf _ hU) (hf _ hV) hcov
      ⟨f x, hx, mem_image_of_mem f hxU⟩ ⟨f y, hy, mem_image_of_mem f hyV⟩
  have hinc : f ⁻¹' {f a} ⊆ f ⁻¹' S := preimage_mono (singleton_subset_iff.mpr hs)
  obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.mp (hfib (f a)) U V hU hV
    (hinc.trans hc) ⟨a, rfl, ha⟩ ⟨b, he, hb⟩
  exact ⟨z, hinc hz, hz'⟩

variable {μ : X → E}

/-- Local convexity charts can be lifted to a local homeomorphism when
they can be taken arbitrarily small. -/
theorem exists_isConvexChart_comp_of_isLocalHomeomorph
    (hμ : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)
    {p : Y → X} (hp : IsLocalHomeomorph p) (y : Y) :
    ∃ U, y ∈ U ∧ TauCeti.IsConvexChart (μ ∘ p) U := by
  obtain ⟨e, hy, he⟩ := hp y
  obtain ⟨U, -, hU⟩ := exists_isConvexChart_of_openPartialHomeomorph
    (f := μ ∘ p) (g := μ) e hy (by rw [he]) (hμ (e y)) _ (univ_mem : univ ∈ 𝓝 y)
  exact ⟨U, hU⟩

/-- The levels of all linear components are preconnected. Only the joint
map is required to be proper. -/
theorem isPreconnected_level_of_isConvexChart [T2Space X] [ConnectedSpace X]
    [FiniteDimensional ℝ E] (hproper : IsProperMap μ)
    (hloc : ∀ x, ∃ U, x ∈ U ∧ TauCeti.IsConvexChart μ U) (L : E →ₗ[ℝ] ℝ) (t : ℝ) :
    IsPreconnected {x | L (μ x) = t} := by
  let S := range μ ∩ L ⁻¹' {t}
  have hs : Convex ℝ S :=
    (hproper.convex_range_of_isConvexChart hloc).inter ((convex_singleton _).linear_preimage L)
  have he : {x | L (μ x) = t} = μ ⁻¹' S := by
    ext x
    exact ⟨fun h ↦ ⟨mem_range_self _, h⟩, fun h ↦ h.2⟩
  rw [he]
  exact isPreconnected_preimage_of_isClosedMap hproper.isClosedMap
    (hproper.isPreconnected_preimage_singleton_of_isConvexChart hloc)
    hs.isPreconnected inter_subset_left

/-- A compactness-preserving local homeomorphism transports level
connectedness even when its restriction to a level is not known to be trivial. -/
theorem isPreconnected_level_comp_of_isConvexChart [T2Space Y] [ConnectedSpace Y]
    [FiniteDimensional ℝ E] (hproper : IsProperMap μ)
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)
    {p : Y → X} (hp : IsLocalHomeomorph p) (hpc : IsProperMap p)
    (L : E →ₗ[ℝ] ℝ) (t : ℝ) :
    IsPreconnected {y | L (μ (p y)) = t} :=
  isPreconnected_level_of_isConvexChart (hproper.comp hpc)
    (exists_isConvexChart_comp_of_isLocalHomeomorph hloc hp) L t

end LeanGeometry
