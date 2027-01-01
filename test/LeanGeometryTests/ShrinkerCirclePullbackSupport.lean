module

import LeanGeometry.Bridges.Kahler.ShrinkerCirclePullbackSupport
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)
    {k : ℕ} (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)

include hh
-- Smoothness on just one lift suffices for the equivalence.
example (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E)) {K : Set Q} :
    (∀ z ∈ C.liftedOverlap D, C.proj z ∉ K →
      (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z) = 0) ↔
    (∀ z ∈ D.liftedOverlap C, D.proj z ∉ K →
      (R (P (D.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) z) = 0) :=
  ⟨fun hzero ↦ C.pullback_eq_zero_of_comp_proj D hh P R hP hzero,
    D.pullback_eq_zero_of_comp_proj C hh P R (C.contDiffOn_comp_proj_liftedOverlap D hh hP)⟩

assert_no_sorry pullback_eq_zero_of_comp_proj

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
