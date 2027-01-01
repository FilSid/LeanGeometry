module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleChangeOfCover
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open Filter TopologicalSpace
open scoped Distributions Topology

namespace IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold ContDiff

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
local notation "H" => (stabilizer Circle x.val)

example {θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    (hθ : ∀ (g : H) (z : E), z ∈ C.liftedOverlap D →
      θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ))
    (v : Fin (m + m + 2) → E) (g : H) {z : E} (hz : z ∈ C.liftedOverlap D) :
    let f := fun y ↦ Real.log (C.ramificationDensity (C.proj y)) •
      testDDC (C.liftedOverlap D) (m + m) θ y v
    f z = |((C.ρ g).restrictScalars ℝ).det| • f (C.ρ g z) :=
  C.smul_testDDC_action D (fun a ↦ Real.log (C.ramificationDensity a)) hθ v g hz

end IsPositiveForm.CircleQuotientChart
end LeanGeometry.Kahler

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

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y) (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    {θ : 𝓓(C.liftedOverlap D, (Fin (m + 1) → ℂ) [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, (Fin (m + 1) → ℂ) [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    (hC : ∀ a ∈ C.liftedOverlap D, DifferentiableAt ℝ (P ∘ C.proj) a)
    (hD : ∀ a ∈ D.liftedOverlap C, DifferentiableAt ℝ (P ∘ D.proj) a)
    (hθ : ∀ a ∈ C.liftedOverlap D, θ a =
      (R (P (C.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) a))
    (hη : ∀ a ∈ D.liftedOverlap C, η a =
      (R (P (D.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) a))


open MeasureTheory

-- The chart actions and the transition law follow from the common
-- coordinate pullback, without any hypothesis about the integrals.
include hC hD hθ hη in
example [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun y : X ↦ g • y) q b u v = w.val q b ![u, v])
    (v : Fin (m + m + 2) → E) :
    (Nat.card H : ℝ)⁻¹ • (∫ z, Real.log (C.ramificationDensity (C.proj z)) •
      testDDC (C.liftedOverlap D) (m + m) θ z v) =
    (Nat.card (stabilizer Circle x'.val) : ℝ)⁻¹ • ∫ z, Real.log (D.ramificationDensity (D.proj z)) •
      testDDC (D.liftedOverlap C) (m + m) η z v := by
  refine C.inv_card_smul_integral_log_ramificationDensity_eq D hh hp
    (C.testForm_pullback_action D P R hC hθ)
    (D.testForm_pullback_action C P R hD hη) ?_ v
  intro A z hz ha hd he
  have hd' : ContDiffAt ℂ 2 A z := hd.contMDiffAt.contDiffAt.of_le (by simp)
  exact C.testForm_pullback_transition D P R hD hθ hη hz ha
    ((hd'.restrict_scalars ℝ).differentiableAt two_ne_zero) he

assert_no_sorry smul_testDDC_action
assert_no_sorry inv_card_smul_integral_smul_testDDC_eq
assert_no_sorry inv_card_smul_integral_log_ramificationDensity_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.inv_card_smul_integral_eq_of_local_change
