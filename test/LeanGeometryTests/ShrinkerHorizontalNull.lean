module

import LeanGeometry.Bridges.Kahler.HorizontalNull
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Filter Set
open scoped Manifold ContDiff ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hdim : 0 < d)
    (J : Matrix (Fin n) (Fin n) ℂ) (hJ : Function.Injective J.mulVec)
    (β : Matrix (Fin d) (Fin d) ℂ)
    (hL : let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
      (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0)
    (hdet : let T := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
      T.det.re = T.toBlocks₂₂.det.re * β.det.re) :
    ∃ v : V, v ≠ 0 ∧ metricMatrix hs.positive.ricci e z *ᵥ v = 0 ∧
      ∀ u, hs.positive.ricci.val e z ![v,u] = 0 := by
  exact hs.exists_ricci_null_of_det_eq hR Φ hγ hd e hz σ hdim J hJ β hL hdet

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_ricci_null_of_det_eq
