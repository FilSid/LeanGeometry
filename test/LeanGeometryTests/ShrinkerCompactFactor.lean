module

import LeanGeometry.Geometry.Kahler.CompactFactor
import LeanGeometry.Geometry.Kahler.HolomorphicProduct
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Function
open scoped Manifold ContDiff
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

-- After a global splitting, the regular fiber suffices. Compactness of
-- the second factor is obtained before applying the positive point test.
example {n k m : ℕ} {F N X : Type*} [TopologicalSpace F] [TopologicalSpace N] [TopologicalSpace X]
    [ChartedSpace V(m) F] [ChartedSpace V(m) N] [ChartedSpace V(n) X]
    [IsManifold I(m) ω F] [IsManifold I(m) ω N] [IsManifold I(n) ω X]
    [CompactSpace F] [ConnectedSpace F] [PreconnectedSpace N] [T2Space N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (ι : F → X) (hp : MDifferentiable I(m) I(k) (fun x ↦ (φ (ι x)).1))
    (hq : ContMDiff I(m) I(m) ω (fun x ↦ (φ (ι x)).2))
    (hi : ∀ x, Injective (mfderiv I(m) (I(k).prod I(m)) (φ ∘ ι) x))
    (hr : ∃ (e : Chart n X) (z : V(n)), z ∈ e.val.target ∧
      ∀ v : V(n), v ≠ 0 → 0 < hw.ricci.val e z ![v, Complex.I • v]) : CompactSpace X := by
  have : CompactSpace N := (compact_factor_of_immersion hp hq hi).2
  exact h.compactSpace_of_ricci_pos hw hb hr

assert_no_sorry LeanGeometry.Kahler.compact_factor_of_immersion
