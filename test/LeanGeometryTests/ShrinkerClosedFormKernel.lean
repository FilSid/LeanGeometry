module

import LeanGeometry.Geometry.Kahler.ClosedFormKernel
import Mathlib.Util.AssertNoSorry

open Filter KAWA LeanGeometry.Kahler
open scoped Topology

section Flat

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

example {β : E → E [⋀^Fin 2]→L[𝕜] F} {y : E} {U V : E → E}
    (hβ : DifferentiableAt 𝕜 β y) (hu : DifferentiableAt 𝕜 U y) (hv : DifferentiableAt 𝕜 V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t : E, β x ![U x,t] = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t : E, β x ![V x,t] = 0) (t : E) :
    β y ![VectorField.lieBracket 𝕜 U V y,t] = -extDeriv β y ![U y,V y,t] :=
  ContinuousAlternatingMap.apply_lieBracket_eq_neg_extDeriv hβ hu hv hU hV t

end Flat

section Chart

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) {U V : E → E}
    (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t : E, chartRealMetric b e x (U x) t = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t : E, chartRealMetric b e x (V x) t = 0) (t : E) :
    chartRealMetric b e y (fderiv ℝ V y (U y) - fderiv ℝ U y (V y)) t = 0 :=
  closedForm_kernel_bracket b e hy hu hv hU hV t

end Chart

assert_no_sorry ContinuousAlternatingMap.apply_lieBracket_eq_neg_extDeriv
assert_no_sorry LeanGeometry.Kahler.closedForm_kernel_bracket
