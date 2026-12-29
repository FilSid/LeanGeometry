module

import LeanGeometry.KahlerRicciFlow.CalabiTensor
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Fin n → Fin n → ℂ)

assert_no_sorry KAWA.calabi_tensor_second

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (v : V) :
    let G := metricMatrix g e
    let J := chernFrame G z
    let H := fun y ↦ (J y)ᴴ * G y * J y
    let A : V → Tns := fun y ↦ pullThree (J y) (relativeMetricDerivative b g e y)
    let D : V → Fin n → Mat := connectionDifferenceFrame b g e z
    fderiv ℝ (fderiv ℝ A) z v v = fun k ↦
      fderiv ℝ (fderiv ℝ H) z v v * D z k + G z * fderiv ℝ (fderiv ℝ D) z v v k :=
  calabi_tensor_second hb hg e hz v

-- Raising the output recovers the connection Hessian after removing the metric term.
example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (v : V) (k : Fin n) :
    let G := metricMatrix g e
    let J := chernFrame G z
    let H := fun y ↦ (J y)ᴴ * G y * J y
    let A : V → Tns := fun y ↦ pullThree (J y) (relativeMetricDerivative b g e y)
    let D := connectionDifferenceFrame b g e z
    (G z)⁻¹ * (Matrix.of (fderiv ℝ (fderiv ℝ A) z v v k) -
      fderiv ℝ (fderiv ℝ H) z v v * D z k) = fderiv ℝ (fderiv ℝ D) z v v k := by
  intro G J H A D
  rw [calabi_tensor_second hb hg e hz v]
  change (G z)⁻¹ * (fderiv ℝ (fderiv ℝ H) z v v * D z k + G z * fderiv ℝ (fderiv ℝ D) z v v k -
    fderiv ℝ (fderiv ℝ H) z v v * D z k) = _
  rw [add_sub_cancel_left, Matrix.nonsing_inv_mul_cancel_left _
    _ (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hg e hz).det_pos.ne')]

end KAWA
