module

import LeanGeometry.Geometry.Kahler.PrimitiveSchur
import Mathlib.Util.AssertNoSorry

/-! # Uniform block bounds for the pullback metric -/

open LeanGeometry.Kahler
open Filter Set KAWA Matrix Complex
open scoped Topology Manifold ContDiff ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (a : ℝ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (e : Chart n X) (hm : ∀ z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (σ : Fin n ≃ Fin d ⊕ Fin r) {K : Set V} (hK : IsCompact K) (P : V → V)
    (hP : ∀ z ∈ K, P z ∈ e.val.target ∧ ContDiffAt ℂ 2 P z ∧ Function.Injective (fderiv ℂ P z)) :
    ∃ C : ℝ, ∀ z ∈ K,
      let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
      let F := rescaledMetricMatrix w Φ a e (P z)
      let A := limUnder atTop F
      ∀ β : Matrix (Fin d) (Fin d) ℂ,
        (Jᴴ * A * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 →
        ∀ t : ℝ, 0 ≤ t →
          let T := (Jᴴ * F t * J).submatrix σ.symm σ.symm
          let H := T.toBlocks₁₁ - β
          let B := T.toBlocks₁₂
          let D := T.toBlocks₂₂
          β.PosSemidef ∧ (fromBlocks H B Bᴴ D).PosSemidef ∧ D.PosDef ∧
            (β + H).trace.re ≤ C ∧ fromBlocks (β + H) B Bᴴ D = T :=
  IsPositiveForm.exists_schur_bounds hw Φ a hd e hm σ hK P hP

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_schur_bounds
