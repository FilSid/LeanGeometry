module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleNormalizedRicci
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp
example (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
    (Nat.card (stabilizer Circle x.val) : ℝ)⁻¹ •
        (∫ z, Real.log (C.ramificationDensity (C.proj z)) •
          testDDC (C.liftedOverlap C) (m + m) θ z v) =
      C.smoothRicciPairing θ + (2 * Real.pi) • C.ramificationPairing θ :=
  (C.inv_card_smul_integral_log_ramificationDensity_eq_pairings hh hp θ).2.2.2

assert_no_sorry inv_card_smul_integral_log_ramificationDensity_eq_pairings

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
