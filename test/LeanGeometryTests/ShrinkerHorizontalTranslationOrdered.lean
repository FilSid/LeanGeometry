module

import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrdered
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex
open scoped Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example [T3Space X] (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (s r : Fin d → FunR) (Z : X → C)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z)
    (hs : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y v = 0)
    (hr : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y v = 0)
    (hss : ∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hw.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hw.gradientPair (s i) (r j) x = 0) :
    ∃ A B : C → X → X, Continuous (Function.uncurry A) ∧ Continuous (Function.uncurry B) ∧
      (∀ u x, A u (B u x) = x) ∧ (∀ u x, B u (A u x) = x) ∧
      (∀ u x, Z (A u x) = Z x + u) ∧ (∀ u x, Z (B u x) = Z x - u) ∧
      (∀ u (e q : Chart n X) z, z ∈ e.val.target → A u (e.val.symm z) ∈ q.val.source →
        let F := fun p : C × V ↦ q.val (A p.1 (e.val.symm p.2))
        ContDiffAt ℂ ω F (u,z) ∧ ∃ D : V →L[ℂ] V,
          (∀ v b, w.val q (F (u,z)) ![D v,D b] = w.val e z ![v,b]) ∧
          ∀ a v, fderiv ℂ F (u,z) (a,v) =
            D (v + ∑ i, a i • hw.chartGradient (s i) e z)) ∧
      (∀ u (e q : Chart n X) z, z ∈ e.val.target → B u (e.val.symm z) ∈ q.val.source →
        let F := fun p : C × V ↦ q.val (B p.1 (e.val.symm p.2))
        ContDiffAt ℂ ω F (u,z) ∧ ∃ D : V →L[ℂ] V,
          (∀ v b, w.val q (F (u,z)) ![D v,D b] = w.val e z ![v,b]) ∧
          ∀ a v, fderiv ℂ F (u,z) (a,v) =
            D (v - ∑ i, a i • hw.chartGradient (s i) e z)) ∧
      ∀ x, A 0 x = x :=
  hw.exists_ordered_translations hc s r Z hZ hI hs hr hss hrr hsr

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_ordered_translations
