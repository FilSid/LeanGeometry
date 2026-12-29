module

import LeanGeometry.Geometry.Kahler.DirectImageMixed
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Complex
open scoped ContDiff

local notation "V(" m ")" => (Fin m → ℂ)
variable {n d r : ℕ}

example (P : V(n) ≃L[ℂ] (V(d) × V(r))) {g : V(d) × V(r) → ℝ}
    {y : V(d)} {z : V(r)} (hg : ContDiffAt ℝ 2 (g ∘ P) (P.symm (y,z)))
    (hn : ∀ u, 0 ≤ -(localDDC (g ∘ P) (P.symm (y,z)) ![u,I • u])) (v : V(d)) :
    let S := fun w ↦ holomorphicPart (fderiv ℝ (fun t ↦ g (t,w)) y) v
    let R := -(localDDC (fun t ↦ g (t,z)) y ![v,I • v]) / 2
    0 ≤ R ∧ ∀ b,
      let K := -(localDDC (fun w ↦ g (y,w)) z ![b,I • b]) / 2
      0 ≤ K ∧ ‖star (barCoeffs S z) ⬝ᵥ b‖ ^ 2 ≤ R * K :=
  mixed_score_bound P hg hn v

assert_no_sorry LeanGeometry.Kahler.mixed_score_bound
