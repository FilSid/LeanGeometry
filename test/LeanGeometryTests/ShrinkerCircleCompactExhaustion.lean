module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleCompactExhaustion
import LeanGeometry.Bridges.Kahler.ShrinkerCircleFreeSheets
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Set MulAction Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {ι : Type*} {x : ι → hw.circleLevel u hgen t}

local notation "E" => (Fin (n - 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

assert_no_sorry exists_compact_exhaustion_of_isOpen

example [Fintype ι] (A : ∀ i, hw.CircleQuotientChart u hgen t (x i))
    (hv : ∀ q : Q, ∃ i, q ∈ (A i).V) (i j : ι) :
    ∃ K : ℕ → Set Q, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ (A i).freeOverlap (A j)) ∧
      Monotone K ∧ ∀ q ∈ (A i).freeOverlap (A j), ∀ᶠ n in atTop, q ∈ K n :=
  exists_compact_exhaustion_of_isOpen A hv ((A i).isOpen_freeOverlap (A j))

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
