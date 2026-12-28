module

import LeanGeometry.Geometry.Kahler.SchurProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Matrix
open scoped ComplexOrder

variable {n d r : ℕ}
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

example (σ : Fin n ≃ Fin d ⊕ Fin r) {G L : M(n)}
    (hG : G.PosDef) (hLpos : L.PosSemidef) (hle : (G - L).PosSemidef)
    (J : M(n)) (hJ : Function.Injective J.mulVec) (β : M(d))
    (hL : (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0)
    (hdet : let T := (Jᴴ * G * J).submatrix σ.symm σ.symm
      T.det.re = T.toBlocks₂₂.det.re * β.det.re) :
    (G⁻¹ * L) ^ 2 = G⁻¹ * L ∧ (G⁻¹ * L).trace = (d : ℂ) := by
  exact projection_trace_of_det_eq σ hG hLpos hle J hJ β hL hdet

example (σ : Fin n ≃ Fin 0 ⊕ Fin r) {G L : M(n)}
    (hG : G.PosDef) (hLpos : L.PosSemidef) (hle : (G - L).PosSemidef)
    (J : M(n)) (hJ : Function.Injective J.mulVec) (β : M(0))
    (hL : (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0)
    (hdet : let T := (Jᴴ * G * J).submatrix σ.symm σ.symm
      T.det.re = T.toBlocks₂₂.det.re * β.det.re) :
    (G⁻¹ * L) ^ 2 = G⁻¹ * L ∧ (G⁻¹ * L).trace = 0 := by
  simpa only [Nat.cast_zero] using projection_trace_of_det_eq σ hG hLpos hle J hJ β hL hdet

assert_no_sorry LeanGeometry.Kahler.projection_trace_of_det_eq
