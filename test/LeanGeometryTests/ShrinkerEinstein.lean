module

import LeanGeometry.Geometry.Kahler.ProductEinstein
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)

-- Post-splitting conclusion with no sign or soliton assumptions on N.
example {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(m) N]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]
    [T3Space X] [T3Space N] [CompactSpace N] [PreconnectedSpace N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {c a : ℝ}
    (h : IsHolomorphicProduct w b σ φ) (hs : IsKahlerRicciShrinker w f a)
    (hb : IsKahler b) (hc : ∀ x, hs.positive.scalar x = c) :
    ricciForm b hb = a • b ∧ ∀ z p q, f (φ.symm (z,p)) = f (φ.symm (z,q)) := by
  have hp : IsPositiveForm b := hb
  obtain ⟨he,hf⟩ := h.einstein_factor hs hp hc
  rw [IsPositiveForm.ricci_eq] at he
  refine ⟨he, fun z p q ↦ ?_⟩
  obtain ⟨d,hd⟩ := hf z p
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hd
  exact (hd p (Set.mem_univ p)).trans (hd q (Set.mem_univ q)).symm

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.einstein_factor
