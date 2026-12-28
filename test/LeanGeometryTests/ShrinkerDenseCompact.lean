module

import LeanGeometry.Bridges.Kahler.DenseCompact
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Filter Set
open scoped Manifold ContDiff ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (hp : ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v])
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hvol : ∀ e : Chart n X, e.val.target ⊆ closure {z | z ∈ e.val.target ∧
      ∃ (J : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin d) (Fin d) ℂ),
        Function.Injective J.mulVec ∧
        let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
        let T := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
        (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
        T.det.re = T.toBlocks₂₂.det.re * β.det.re})
    {Y : Type*} [TopologicalSpace Y] (π : X → Y) (hπ : Continuous π)
    (b : OpenPartialHomeomorph Y (Fin d → ℂ)) {y : Y} (hy : y ∈ b.source)
    (hf : (π ⁻¹' {y}).Nonempty) (hc : IsCompact (π ⁻¹' {y})) :
    CompactSpace X := by
  exact hs.compactSpace_of_dense_volume_eq hR Φ hγ hd hp σ hvol π hπ b hy hf hc

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.compactSpace_of_dense_volume_eq
