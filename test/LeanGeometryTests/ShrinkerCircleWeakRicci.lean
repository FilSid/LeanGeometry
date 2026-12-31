module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeakRicci
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory KAWA Complex
open scoped Manifold ContDiff

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

example {U : Set V} (hU : IsOpen U) {g φ : V → ℝ} (hg : ContDiffOn ℝ 2 g U)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (u v : V) :
    Integrable (fun z ↦ g z * localDDC φ z ![u,v]) ∧
    Integrable (fun z ↦ φ z * localDDC g z ![u,v]) ∧
    (∫ z, g z * localDDC φ z ![u,v]) = ∫ z, φ z * localDDC g z ![u,v] :=
  integral_mul_localDDC_of_contDiffOn hU hg hφ hc hs u v

-- The unit-scale case has the coefficient −t for twice the Hessian of the height.
example {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯} (hs : IsKahlerRicciShrinker w f 1)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f 1 u b = 0)
    {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ (C.U : Set (Fin (m + 1 - 1) → ℂ))) (v r : V) :
    Integrable (fun z ↦ -Real.log (C.reducedMatrix z).det.re * localDDC φ z ![v,r]) ∧
    Integrable (fun z ↦ φ z * (C.reducedForm t z -
      t • ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) +
        localDDC (C.ricciCorrection f) z) ![v,r]) ∧
    (∫ z, -Real.log (C.reducedMatrix z).det.re * localDDC φ z ![v,r]) =
      ∫ z, φ z * (C.reducedForm t z -
        t • ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) +
          localDDC (C.ricciCorrection f) z) ![v,r] := by
  simpa only [one_smul, one_mul] using
    C.integral_neg_log_det_reducedMatrix_mul_localDDC hs hhol hf hm hφ hc hφU v r

assert_no_sorry LeanGeometry.Kahler.integral_mul_localDDC_of_contDiffOn
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.integral_neg_log_det_reducedMatrix_mul_localDDC
