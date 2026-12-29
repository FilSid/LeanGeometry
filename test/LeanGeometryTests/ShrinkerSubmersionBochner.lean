module

import LeanGeometry.Geometry.Kahler.SubmersionBochner
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Complex
open scoped Manifold ContDiff RealInnerProductSpace

local notation "V(" k ")" => (Fin k → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example
    (hw : IsPositiveForm w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, I • v])
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hiso : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      ∃ H : Set V(n), (∀ u v, v ∈ H → realMetricPairing (w.val e z) (T u) (T v) =
        ⟪euclideanModelEquiv d (D u), euclideanModelEquiv d (D v)⟫) ∧
        Set.SurjOn D H Set.univ) :
    ∃ s r : Fin d → FunR,
      (∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ)) ∧
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y v = 0) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y v = 0) ∧
      (∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hw.gradientPair (r i) (r j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hw.gradientPair (s i) (r j) x = 0) ∧
      ∀ i (e : Chart n X) z, z ∈ e.val.target →
        fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1 :=
  hw.exists_parallel_frame_of_holomorphic_submersion hR Z hh hiso

assert_no_sorry IsPositiveForm.exists_parallel_frame_of_holomorphic_submersion
