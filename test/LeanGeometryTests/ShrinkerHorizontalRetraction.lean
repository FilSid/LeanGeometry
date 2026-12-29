module

import LeanGeometry.Bridges.Kahler.HorizontalRetraction
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Filter Set Complex
open scoped Manifold ContDiff Topology

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "C" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [T3Space X] (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (s r : Fin d → FunR) (Z : X → C)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z)
    (hs : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y v = 0)
    (hr : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y v = 0)
    (hss : ∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hw.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hw.gradientPair (s i) (r j) x = 0) :
    ∃ R : X → X, Continuous R ∧ (∀ x, Z (R x) = 0) ∧ (∀ x, R (R x) = R x) ∧
      (∀ (e q : Chart n X) z, z ∈ e.val.target → R (e.val.symm z) ∈ q.val.source →
        ContDiffAt ℂ ω (q.val ∘ R ∘ e.val.symm) z ∧
        ∀ v, fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v = 0 ↔
          v = ∑ i, fderiv ℂ (Z ∘ e.val.symm) z v i • hw.chartGradient (s i) e z) ∧
      ∀ x, ∃ L : C → X, Continuous L ∧ (∀ z, Z (L z) = z) ∧
        (∀ y, R y = R x ↔ L (Z y) = y) ∧
        ∀ (e : Chart n X) z, L z ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) z :=
  hw.exists_horizontal_retraction hc s r Z hZ hhol hI hs hr hss hrr hsr

assert_no_sorry IsPositiveForm.exists_horizontal_retraction
