module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleStabilizer
import LeanGeometry.Bridges.Kahler.ShrinkerTorusCircleReduction
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler KAWA Set MulAction
open scoped Manifold ContDiff

example {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]
    {K : Set X} (hK : IsCompact K) (h : ∀ x ∈ K, ∃ a : Circle, a • x ≠ x) :
    ∃ N : ℕ, ∀ x ∈ K, Finite (stabilizer Circle x) ∧ IsCyclic (stabilizer Circle x) ∧
      Nat.card (stabilizer Circle x) ≤ N :=
  exists_bound_stabilizer_circle_of_no_fixedPoint hK h

assert_no_sorry LeanGeometry.exists_bound_stabilizer_circle_of_no_fixedPoint

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) f t)

include hw hreg

example (x : X) (hx : f x = t) (e : Chart n X) (he : x ∈ e.val.source) :
    hw.chartGradient f e (e.val x) ≠ 0 :=
  hw.chartGradient_ne_zero_of_regular f t hreg x hx e he

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_ne_zero_of_regular

section
variable [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]
    (hgen : ∀ (y : X) (e : Chart n X), y ∈ e.val.source →
      HasDerivAt (fun t ↦ e.val (Circle.exp t • y)) (Complex.I • hw.chartGradient f e (e.val y)) 0)

include hgen

example (x : X) (hx : f x = t) :
    Finite (stabilizer Circle x) ∧ IsCyclic (stabilizer Circle x) :=
  hw.finite_isCyclic_stabilizer_of_regular f hgen t hreg x hx

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.finite_isCyclic_stabilizer_of_regular

example (x : X) (hx : f x = t) : Finite (stabilizer Circle x) :=
  hw.finite_stabilizer_of_regular f hgen t hreg x hx

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.finite_stabilizer_of_regular

example (hc : IsCompact {x | f x = t}) :
    ∃ N : ℕ, ∀ x : hw.circleLevel f hgen t, Finite (stabilizer Circle x) ∧
      IsCyclic (stabilizer Circle x) ∧ Nat.card (stabilizer Circle x) ≤ N :=
  hw.exists_bound_stabilizer_circleLevel f hgen t hreg hc

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_bound_stabilizer_circleLevel
end

-- Apply the uniform bound to the actual action and level of an integral
-- torus direction, including directions that are not primitive.
example [T3Space X] {k : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [MulAction G X] [ContinuousSMul G X] (e : G ≃ₜ* (Fin k → Circle)) (v : Fin k → ℤ)
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (hu : ∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z (fun i ↦ (v i : ℝ)) = Complex.I • hw.chartGradient f q z)
    (hp : IsProperMap f) :
    letI := torusCircleAction X e v
    ∃ N : ℕ, ∀ x : hw.torusCircleLevel e v hh f hu t, Finite (stabilizer Circle x) ∧
      IsCyclic (stabilizer Circle x) ∧ Nat.card (stabilizer Circle x) ≤ N := by
  let := torusCircleAction X e v
  let := continuousSMul_torusCircleAction (X := X) e v
  have hc : IsCompact {x | f x = t} := hp.isCompact_preimage (isCompact_singleton (x := t))
  exact hw.exists_bound_stabilizer_circleLevel f
    (hw.hasDerivAt_torusCircleAction e v hh f hu) t hreg hc
