module

import LeanGeometry.Geometry.Kahler.ProductShrinker
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.IsHolomorphicProduct
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]
  [T3Space X] [T3Space N] [CompactSpace N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
  {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {c : ℝ}

-- Get the shrinker and sign on the very same factor from a metric splitting.
example (h : IsHolomorphicProduct w b σ φ)
    (hs : IsKahlerRicciShrinker w f c) (hb : IsPositiveForm b)
    (hr : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      0 ≤ hs.positive.ricci.val e z ![v,Complex.I • v]) (a : V(k)) :
    ∃ F : C^∞⟮𝓘(ℝ, V(m)), N; ℝ⟯, (∀ y, F y = f (φ.symm (a,y))) ∧
      IsKahlerRicciShrinker b F c ∧ ∀ (g : Chart m N) z, z ∈ g.val.target → ∀ v : V(m),
        0 ≤ hb.ricci.val g z ![v,Complex.I • v] := by
  obtain ⟨F,hF,hF'⟩ := h.shrinker_slice hs hb a
  exact ⟨F,hF,hF',fun g _ hz ↦ h.ricci_nonneg hs.positive hb hr g hz⟩

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.shrinker_slice
