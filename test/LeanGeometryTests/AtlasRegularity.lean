module

import LeanGeometry.KahlerRicciFlow.AtlasRegularity
import Mathlib.Util.AssertNoSorry

open KAWA Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {s : Finset X} {e : X → Chart n X} {U : X → Set (Fin n → ℂ)}
  (u : X → ℝ)
  (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ U i)
  (h : ∀ i ∈ s, ∀ z ∈ U i, ContDiffAt ℝ 2 (u ∘ (e i).val.symm) z)

include hc h

example : ∀ c : Chart n X, ∀ z ∈ c.val.target, ContDiffAt ℝ 2 (u ∘ c.val.symm) z :=
  contDiffAt_of_cover u hc h

-- A second derivative in a chart outside the chosen list can now be used.
example (c : Chart n X) {z : Fin n → ℂ} (hz : z ∈ c.val.target) :
    DifferentiableAt ℝ (fderiv ℝ (u ∘ c.val.symm)) z :=
  ((contDiffAt_of_cover u hc h c z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero

assert_no_sorry KAWA.contDiffAt_of_cover
