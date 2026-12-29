module

import LeanGeometry.Bridges.Kahler.HorizontalBackwardFrame
import Mathlib.Util.AssertNoSorry

/-! The flat projection has a global parallel frame on a simply connected shrinker. -/

open LeanGeometry.Kahler
open KAWA Matrix Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [SimplyConnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    ∃ W : Fin d → X → E, (∀ i x, IsParallelAt w (W i) x) ∧
      ∀ (e : Chart n X) x, x ∈ e.val.source →
        let z := e.val x
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let U := fun i ↦ chartRealField (W i) e (T z)
        let g := chartRealMetric w e (T z)
        (∀ i, P *ᵥ S (U i) = S (U i)) ∧
        (∀ i j, g (U i) (U j) = if i = j then 1 else 0) ∧
        (∀ i j, g (U i) (I • U j) = 0) ∧
        ∀ v : E, P *ᵥ S v = S v →
          v = ∑ i, (g v (U i) • U i + g v (I • U i) • (I • U i)) :=
  hs.exists_parallel_frame_of_limit G p hp hG hP

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_parallel_frame_of_limit
