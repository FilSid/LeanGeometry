module

import LeanGeometry.Geometry.Kahler.ProjectedSupport
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Real Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]

example {j : X → Y} (hj : IsInducing j)
    {K : Set Y} (hK : IsCompact K) {t : X → ℝ} (ht : ∀ x, t x ≠ 0 → j x ∈ K)
    {m : ℕ} {U : Y → Fin m → ℂ} (hU : Continuous U)
    (P : MvPolynomial (Fin m) ℂ) (hP : ∀ y, y ∉ range j → MvPolynomial.eval (U y) P = 0)
    (k : ℕ) :
    HasCompactSupport (fun x ↦
      smoothTransition (((k : ℝ) + 1) * ‖MvPolynomial.eval (U (j x)) P‖ ^ 2 - 1) * t x) := by
  exact hasCompactSupport_projection hj hK ht hU P hP k

assert_no_sorry LeanGeometry.Kahler.hasCompactSupport_projection
