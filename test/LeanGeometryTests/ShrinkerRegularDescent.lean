module

import LeanGeometry.Bridges.Kahler.RegularDescent
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Filter Set KAWA Topology Function
open Real (exp)
open scoped Manifold ContDiff

variable {n k r d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {π : X → Y} {p : Y → Fin d → ℂ}
local notation "V" => (Fin n → ℂ)

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {U : ℝ → X → ℝ} {G : X → ℝ} {a : ℝ} (ha : 0 < a)
    (hU : TendstoLocallyUniformly U (fun x ↦ G x / a) atTop) (hg : Continuous G)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ (v : V) (s : ℝ),
      0 ≤ exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v))
    (σ : Fin n ≃ Fin k ⊕ Fin r) (hπ : IsQuotientMap π)
    {S : Set Y} (ho : IsOpen S) (hr : S ⊆ regularValues n k π p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) ∈ S →
      ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hK : ∀ y ∈ S, IsCompact (π ⁻¹' {y})) (hC : ∀ y ∈ S, IsPreconnected (π ⁻¹' {y})) :
    ∃ H : Y → ℝ, ContinuousOn H S ∧ (∀ x, π x ∈ S → G x = H (π x)) ∧
      ∀ H' : Y → ℝ, (∀ x, π x ∈ S → G x = H' (π x)) → EqOn H' H S := by
  exact exists_regular_descended_potential w Φ ha hU hg hd hp σ hπ ho hr hh hK hC

assert_no_sorry LeanGeometry.Kahler.exists_regular_descended_potential
