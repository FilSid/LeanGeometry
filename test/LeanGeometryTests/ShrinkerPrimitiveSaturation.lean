module

import LeanGeometry.Geometry.Kahler.PrimitiveSaturation
import Mathlib.Util.AssertNoSorry

/-! # Product bound and saturated determinant in adapted frames -/

open LeanGeometry.Kahler
open KAWA Matrix Set
open scoped ComplexOrder Manifold ContDiff

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (β : Matrix (Fin d) (Fin d) ℂ) (hβ : β.PosSemidef)
    (hdom : let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
            (metricMatrix w e z - Rᴴ * β * R).PosSemidef) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    horizontalMixedDensity w Q w T (e.val.symm z) * β.det.re ∈ Icc (0 : ℝ) 1 :=
  IsPositiveForm.vertical_mul_det_mem_Icc hw σ hd S T hS hT u hu hs e hz β hβ hdom

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.vertical_mul_det_mem_Icc

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (hs : Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (β : Matrix (Fin d) (Fin d) ℂ) (L : Matrix (Fin n) (Fin n) ℂ)
    (hL : let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
          L = Rᴴ * β * R)
    (he : let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
          horizontalMixedDensity w Q w T (e.val.symm z) * β.det.re = 1) :
    ∃ J : Matrix (Fin n) (Fin n) ℂ, Function.Injective J.mulVec ∧
      let P := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
      (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
      P.det.re = P.toBlocks₂₂.det.re * β.det.re :=
  IsPositiveForm.exists_frame_of_vertical_mul_det_eq_one hw σ T hT u hu e hz hs β L hL he

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_frame_of_vertical_mul_det_eq_one
