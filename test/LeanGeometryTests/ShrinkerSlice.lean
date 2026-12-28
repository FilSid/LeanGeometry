module

import LeanGeometry.Geometry.Kahler.ProductSlice
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.IsHolomorphicProduct
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
  (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (hb : IsPositiveForm b)

-- The inclusion at every Euclidean point is a holomorphic isometry.
include h hw in
example (a : V(k)) (e : Chart n X) (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) :
    let S := e.val ∘ slice φ a ∘ g.val.symm
    ContDiffAt ℂ ω S z ∧ ∀ u v, w.val e (S z) ![fderiv ℂ S z u, fderiv ℂ S z v] =
      b.val g z ![u,v] := by
  intro S
  refine ⟨h.slice_contDiffAt hw a e g hz he, fun u v ↦ ?_⟩
  rw [h.slice_pairing hw a e g hz he, h.snd_slice hw a e g hz he]

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]

include h in
example (hr : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      0 ≤ hw.ricci.val e z ![v,Complex.I • v]) (g : Chart m N) {z : V(m)}
    (hz : z ∈ g.val.target) (v : V(m)) : 0 ≤ hb.ricci.val g z ![v,Complex.I • v] :=
  h.ricci_nonneg hw hb hr g hz v

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.slice
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.continuous_slice
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.slice_contDiffAt
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.slice_pairing
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.snd_slice
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.slice_ricci
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.ricci_nonneg
