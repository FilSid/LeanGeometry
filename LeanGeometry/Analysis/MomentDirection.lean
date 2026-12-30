module

public import LeanGeometry.Analysis.MomentLevel
public import LeanGeometry.Analysis.MomentSublevel
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! # Proper components of locally convex moment maps

One component with compact sublevels makes the joint map proper. Local convexity
then gives convexity of the range, so Sun–Zhang's perturbation estimate applies.
The level argument on a proper cover still uses the original joint map.
-/

public section
namespace LeanGeometry

open Filter Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : X → V →L[ℝ] ℝ} {ξ : V}

/-- A component with compact sublevels forces the whole moment map to be proper. -/
theorem isProperMap_of_isCompact_sublevel_apply (hμ : Continuous μ)
    (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t}) : IsProperMap μ := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hμ, ?_⟩
  intro K h
  obtain ⟨B, hB⟩ := (h.image (ContinuousLinearMap.apply ℝ ℝ ξ).continuous).bddAbove
  exact (hK B).of_isClosed_subset (h.isClosed.preimage hμ) fun _ hx ↦
    hB (mem_image_of_mem _ hx)

/-- A continuous exhaustion on a preconnected noncompact space takes every value
above any one of its values. -/
theorem mem_range_of_isCompact_sublevel [PreconnectedSpace X] [NoncompactSpace X]
    {u : X → ℝ} (hu : Continuous u) (hK : ∀ t : ℝ, IsCompact {x | u x ≤ t})
    {x : X} {t : ℝ} (ht : u x ≤ t) : t ∈ range u := by
  have h : ¬ ∀ y, u y ≤ t := fun h ↦ (hK t).ne_univ (eq_univ_of_forall h)
  obtain ⟨y, hy⟩ := not_forall.mp h
  exact intermediate_value_univ x y hu ⟨ht, le_of_not_ge hy⟩

variable [FiniteDimensional ℝ V]

/-- The joint map only needs local convexity charts. A uniform linear lower bound
controls all nearby components, which are proper and have compact sublevels. -/
theorem exists_eventually_isProperMap_apply_of_isConvexChart [T2Space X] [PreconnectedSpace X]
    (hμ : Continuous μ) (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t})
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U) :
    ∃ b : ℝ, ∀ᶠ η in 𝓝 ξ,
      (∀ x, (μ x ξ + b) / 2 ≤ μ x η) ∧
      (∀ x, b ≤ μ x η) ∧
      (∀ t : ℝ, IsCompact {x | μ x η ≤ t}) ∧
      IsProperMap (fun x ↦ μ x η) := by
  have hs : Convex ℝ (range μ) := by
    apply (isProperMap_of_isCompact_sublevel_apply hμ hK).convex_range_of_isConvexChart
    intro x
    obtain ⟨U, -, hU⟩ := hloc x _ univ_mem
    exact ⟨U, hU⟩
  let A : V → (V →L[ℝ] ℝ) →ᵃ[ℝ] ℝ :=
    fun v ↦ (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap.toAffineMap
  have hA : Continuous fun q : V × (V →L[ℝ] ℝ) ↦ A q.1 q.2 :=
    continuous_snd.clm_apply continuous_fst
  exact exists_eventually_isProperMap_of_convex_range (ξ := ξ) hμ hs hA hK

/-- On any connected proper cover, the levels of every component are preconnected.
Compact sublevels are only required in the original direction downstairs. -/
theorem isPreconnected_level_apply_comp_of_isConvexChart [T2Space Y] [ConnectedSpace Y]
    (hμ : Continuous μ) (hK : ∀ t : ℝ, IsCompact {x | μ x ξ ≤ t})
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)
    {p : Y → X} (hp : IsLocalHomeomorph p) (hpc : IsProperMap p) (η : V) (t : ℝ) :
    IsPreconnected {y | μ (p y) η = t} :=
  isPreconnected_level_comp_of_isConvexChart (isProperMap_of_isCompact_sublevel_apply hμ hK)
    hloc hp hpc (ContinuousLinearMap.apply ℝ ℝ η).toLinearMap t

end LeanGeometry
