module

public import LeanGeometry.Geometry.Kahler.RegularFiber
public import LeanGeometry.Geometry.Kahler.ProductFiberSlice

/-! # The compact factor from one regular fiber

Only one fiber of the given projection is involved. The holomorphic
product may have been constructed by a different system of coordinates.
-/

public section
namespace LeanGeometry.Kahler.IsHolomorphicProduct

open KAWA Set Function
open scoped ContDiff Manifold

local notation "V(" k ")" => (Fin k → ℂ)
local notation "I(" k ")" => 𝓘(ℂ, V(k))
variable {n r d m : ℕ} {X N Y : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [TopologicalSpace Y] [PreconnectedSpace X] [T2Space N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms r N)}
    {σ : Fin n ≃ Fin d ⊕ Fin r} {φ : X ≃ₜ V(d) × N} {π : X → Y} {i : Y → V(m)}

/-- A compact connected regular fiber of complementary dimension fills
one entire slice of a holomorphic metric product. -/
theorem image_regular_fiber (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (hπ : Continuous π)
    {y : Y} (hy : y ∈ regularValues n d π i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) = y →
      ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hK : IsCompact (π ⁻¹' {y})) (hC : IsConnected (π ⁻¹' {y})) :
    (∃ z, φ '' (π ⁻¹' {y}) = {z} ×ˢ (univ : Set N)) ∧ CompactSpace N := by
  let F := {x // π x = y}
  let : CompactSpace F := isCompact_iff_compactSpace.mp hK
  let : ConnectedSpace F := isConnected_iff_connectedSpace.mp hC
  obtain ⟨C, hm, hi⟩ := exists_regular_fiber_manifold σ hπ hh hy
  obtain ⟨⟨z, hz⟩, hc⟩ := h.compact_factor_of_immersion
    (ι := (Subtype.val : F → X)) hw continuous_subtype_val
    (fun g e t ht he ↦ ⟨(hi g e t ht he).1, (hi g e t ht he).2.1⟩)
  refine ⟨⟨z, ?_⟩, hc⟩
  rw [← hz]
  ext q
  exact ⟨fun ⟨x, hx, he⟩ ↦ ⟨⟨x, hx⟩, he⟩, fun ⟨x, he⟩ ↦ ⟨x.val, x.property, he⟩⟩

end LeanGeometry.Kahler.IsHolomorphicProduct
