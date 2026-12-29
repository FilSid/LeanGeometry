module

import LeanGeometry.Geometry.Kahler.ProductRegularFiber
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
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

example (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (hπ : Continuous π)
    {y : Y} (hy : y ∈ regularValues n d π i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) = y →
      ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hK : IsCompact (π ⁻¹' {y})) (hC : IsConnected (π ⁻¹' {y})) :
    (∃ z, φ '' (π ⁻¹' {y}) = {z} ×ˢ (univ : Set N)) ∧ CompactSpace N :=
  h.image_regular_fiber hw hπ hy hh hK hC

assert_no_sorry IsHolomorphicProduct.image_regular_fiber
