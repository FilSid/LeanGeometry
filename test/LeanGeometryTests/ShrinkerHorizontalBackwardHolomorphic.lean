module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardHolomorphic
import Mathlib.Util.AssertNoSorry

/-! The rotation identity implies holomorphicity of the gradient. -/

open LeanGeometry.Kahler
open KAWA Matrix Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X)
    (hh : ∀ y : E, S y ∈ e.val.target → ∀ v,
      let H := chartRealCovDeriv w e (hw.chartRealGradient p e) y
      H (I • v) = I • H v)
    {z : V} (hz : z ∈ e.val.target) : ContDiffAt ℂ ω (hw.chartGradient p e) z :=
  hw.contDiffAt_chartGradient_of_hessian_rotate p e hh hz

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contDiffAt_chartGradient_of_hessian_rotate
