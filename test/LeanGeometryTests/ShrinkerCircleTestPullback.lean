module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleTestPullback
import LeanGeometry.Bridges.Kahler.TestComplexHessianPullback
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

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

variable {k : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y) (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
    {θ : 𝓓(C.liftedOverlap D, (Fin (m + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, (Fin (m + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    (hC : ∀ a ∈ C.liftedOverlap D, DifferentiableAt ℝ (P ∘ C.proj) a)
    (hD : ∀ a ∈ D.liftedOverlap C, DifferentiableAt ℝ (P ∘ D.proj) a)
    (hθ : ∀ a ∈ C.liftedOverlap D, θ a =
      (R (P (C.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) a))
    (hη : ∀ a ∈ D.liftedOverlap C, η a =
      (R (P (D.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) a))

include hC hD hθ hη in
example {A : E → E} {z : E} (hz : z ∈ C.liftedOverlap D)
    (ha : A z ∈ D.liftedOverlap C) (hd : ContDiffAt ℂ 2 A z)
    (he : ∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) :
    (∀ (g : H) (a : E), a ∈ C.liftedOverlap D →
      θ a = (θ (C.ρ g a)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ)) ∧
    testDDC (C.liftedOverlap D) k θ z =
      (testDDC (D.liftedOverlap C) k η (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
  refine ⟨C.testForm_pullback_action D P R hC hθ, testDDC_pullback hd ?_⟩
  filter_upwards [(C.liftedOverlap D).isOpen.mem_nhds hz,
    hd.continuousAt.eventually ((D.liftedOverlap C).isOpen.eventually_mem ha),
    hd.eventually (by simp), eventually_eventually_nhds.mpr he] with a h₁ h₂ h₃ h₄
  exact C.testForm_pullback_transition D P R hD hθ hη h₁ h₂
    ((h₃.restrict_scalars ℝ).differentiableAt two_ne_zero) h₄

assert_no_sorry testForm_pullback_action
assert_no_sorry testForm_pullback_transition

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
