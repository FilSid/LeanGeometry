module

import LeanGeometry.Geometry.Kahler.FiberVarianceLevi
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix Complex
open scoped Manifold ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example {f : V → ℝ} {z : V} (hf : ContDiffAt ℝ ∞ f z) :
    complexLeviMatrix (ofRealCLM ∘ f) z = leviMatrix (fderiv ℝ (fderiv ℝ f) z) :=
  complexLeviMatrix_ofReal hf

example {f : V → ℂ} {z : V} (hf : ContDiffAt ℝ ∞ f z) :
    complexLeviMatrix f z = leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (f y).re)) z) +
      I • leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (f y).im)) z) :=
  complexLeviMatrix_split hf

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (u : FunC) (e q : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ q.val.source) :
    ((metricMatrix w e z)⁻¹ * complexLeviMatrix (u ∘ e.val.symm) z).trace =
    ((metricMatrix w q (q.val (e.val.symm z)))⁻¹ *
      complexLeviMatrix (u ∘ q.val.symm) (q.val (e.val.symm z))).trace :=
  hw.complexLeviMatrix_trace_change u e q hz hx

assert_no_sorry LeanGeometry.Kahler.complexLeviMatrix
assert_no_sorry LeanGeometry.Kahler.complexLeviMatrix_ofReal
assert_no_sorry LeanGeometry.Kahler.complexLeviMatrix_split
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.complexLeviMatrix_trace_change
