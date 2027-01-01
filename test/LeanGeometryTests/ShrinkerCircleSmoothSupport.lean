module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothSupport
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MulAction
open scoped Manifold ContDiff Topology

namespace CircleQuotientChart

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example : T2Space Q := hw.orbitQuotient_t2Space u hgen t

include hh in
example {φ : Q → ℝ} {K : Set Q}
    (hK : IsCompact K) (hV : K ⊆ C.V) (h0 : ∀ q, q ∉ K → φ q = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : Set (Fin (m + 2 - 1) → ℂ))) :
    ContDiffOn ℝ ∞ (φ ∘ D.proj) (D.U : Set (Fin (m + 2 - 1) → ℂ)) :=
  C.contDiffOn_comp_proj_of_isCompact D hh hK hV h0 hφ

end CircleQuotientChart

assert_no_sorry orbitQuotient_t2Space
assert_no_sorry CircleQuotientChart.contDiffOn_comp_proj_of_isCompact

end LeanGeometry.Kahler.IsPositiveForm
