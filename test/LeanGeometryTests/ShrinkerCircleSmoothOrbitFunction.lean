module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothOrbitFunction
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTestPullback
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y}

local notation "E" => (Fin (m + 1) → ℂ)

include hh

-- The differentiability hypothesis on the second lift follows from the first.
example {k : ℕ} (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
    {θ : 𝓓(C.liftedOverlap D, E [⋀^Fin k]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, E [⋀^Fin k]→L[ℝ] ℂ)}
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E))
    (hθ : ∀ a ∈ C.liftedOverlap D, θ a =
      (R (P (C.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) a))
    (hη : ∀ a ∈ D.liftedOverlap C, η a =
      (R (P (D.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) a))
    {A : E → E} {z : E} (hz : z ∈ C.liftedOverlap D) (ha : A z ∈ D.liftedOverlap C)
    (hd : DifferentiableAt ℝ A z) (he : ∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) :
    θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
  have hD := C.contDiffOn_comp_proj_liftedOverlap D hh hP
  refine C.testForm_pullback_transition D P R ?_ hθ hη hz ha hd he
  intro a h
  exact (hD.contDiffAt ((D.liftedOverlap C).isOpen.mem_nhds h)).differentiableAt (by simp)

assert_no_sorry contDiffOn_comp_proj_liftedOverlap

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
