module

import LeanGeometry.Geometry.Kahler.DriftBochner
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (u U : FunR) (hU : ∀ x, U x = hs.positive.gradientSq u x)
    {rate : ℝ} (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let H := (chartRealCovDeriv w e (hs.positive.chartRealGradient u e) y).toLinearMap
    let x := e.val.symm (S y)
    hs.positive.driftLaplacian f U x =
      2 * LinearMap.trace ℝ E (H * H) + 2 * (a - rate) * U x :=
  hs.driftLaplacian_gradientSq_eq u U hU hu e hy

example (hs : IsKahlerRicciShrinker w f a)
    (u U : FunR) (hU : ∀ x, U x = hs.positive.gradientSq u x)
    {rate : ℝ} (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x)
    (x : X) :
    4 * (a - rate) * U x ^ 2 + hs.positive.gradientSq U x ≤
      2 * U x * hs.positive.driftLaplacian f U x :=
  hs.driftLaplacian_gradientSq_ge u U hU hu x

-- The energy is supplied by the same metric without a regularity assumption.
example (hs : IsKahlerRicciShrinker w f a) (u : FunR) {rate : ℝ}
    (hu : ∀ x, hs.positive.driftLaplacian f u x = -rate * u x) :
    ∃ U : FunR, (∀ x, U x = hs.positive.gradientSq u x) ∧
      ∀ x, 4 * (a - rate) * U x ^ 2 + hs.positive.gradientSq U x ≤
        2 * U x * hs.positive.driftLaplacian f U x := by
  let U : FunR := ⟨hs.positive.gradientSq u, hs.positive.gradientSq_contMDiff u⟩
  exact ⟨U, fun _ ↦ rfl, hs.driftLaplacian_gradientSq_ge u U (fun _ ↦ rfl) hu⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.driftLaplacian_gradientSq_eq
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.driftLaplacian_gradientSq_ge
