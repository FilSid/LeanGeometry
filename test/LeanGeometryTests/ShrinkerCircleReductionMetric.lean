module

import LeanGeometry.Geometry.Kahler.CircleReductionMetric
import LeanGeometry.Geometry.Kahler.CircleReductionPotential
import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Complex Filter
open scoped ComplexOrder Topology

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : W)

section
variable (w : (Fin (m + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
  (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hG : G.PosDef)
  (hw : ∀ u v : (Fin (m + 1) → ℂ), w ![u,v] = 2 * (star u ⬝ᵥ (G *ᵥ v)).im)

example (i j : Fin m) :
    circleReductionMatrix G i j = G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0 := rfl

example :
    (∀ v i, circleHorizontalLift G v i.succ = v i) ∧
    (∀ v, star η ⬝ᵥ (G *ᵥ circleHorizontalLift G v) = 0) ∧
    (∀ u v, star (circleHorizontalLift G u) ⬝ᵥ (G *ᵥ circleHorizontalLift G v) =
      star u ⬝ᵥ (circleReductionMatrix G *ᵥ v)) :=
  circleHorizontalLift_spec G hG

example (x : W) :
    x = circleHorizontalLift G (fun i : Fin m ↦ x i.succ) + ((G *ᵥ x) 0 / G 0 0) • η :=
  eq_circleHorizontalLift_add G hG x

example : (circleReductionMatrix G).PosDef := circleReductionMatrix_posDef G hG

example (h : G 0 0 ≠ 0) : G.det = G 0 0 * (circleReductionMatrix G).det :=
  det_eq_mul_circleReductionMatrix_det G h

example : w ![η,I • η] = 2 * (G 0 0).re :=
  circleReduction_orbit_norm w G hw

example (x y : W) :
    w ![x,y] =
      -w ![η,x] * (w ![η,I • y] / w ![η,I • η]) -
      -w ![η,y] * (w ![η,I • x] / w ![η,I • η]) +
      2 * (star (fun i : Fin m ↦ x i.succ) ⬝ᵥ
        (circleReductionMatrix G *ᵥ (fun i : Fin m ↦ y i.succ))).im :=
  circleReduction_decomposition w G hG hw x y

example (σ : V →L[ℝ] W) (hσ : ∀ v (i : Fin m), σ v i.succ = v i)
    (ht : ∀ v, w ![η,σ v] = 0) :
    (circleReductionMatrix G).PosDef ∧
    (∀ u v, w ![σ u,σ v] = 2 * (star u ⬝ᵥ (circleReductionMatrix G *ᵥ v)).im) ∧
    (∀ v, v ≠ 0 → 0 < w ![σ v,σ (I • v)]) ∧
    w ![η,I • η] = 2 * (G 0 0).re ∧
    G.det = G 0 0 * (circleReductionMatrix G).det :=
  circleReduction_metric w G hG hw σ hσ ht

end

-- The actual volume convention is that of ωⁿ/n! in the holomorphic frame.
example {X : Type*} [TopologicalSpace X] [ChartedSpace W X]
    {w : ↥(closedForms (m + 1) X)} (hw : IsPositiveForm w)
    (e : Chart (m + 1) X) {z : W} (hz : z ∈ e.val.target) :
    2 * hw.volume.density e z =
      w.val e z ![η,I • η] * (circleReductionMatrix (metricMatrix w e z)).det.re := by
  have hG := hw.posDef e hz
  have hd := Complex.pos_iff.mp (hG.diag_pos (i := 0))
  rw [hw.volume_apply e hz, det_eq_mul_circleReductionMatrix_det _ hG.diag_pos.ne',
    circleReduction_orbit_norm _ _ (metricMatrix_eval w e hz), mul_re, ← hd.2, zero_mul,
    sub_zero, mul_assoc]

-- The local potential on the actual section induces the positive reduced matrix.
example {F : W → ℝ} {y : V → ℝ} {z : V} (b : ℝ) (hy : ContDiffAt ℝ 2 y z)
    (hF : ContDiffAt ℝ 2 F (circleReductionSection y z))
    (hd : ∀ᶠ x in 𝓝 z, fderiv ℝ F (circleReductionSection y x) η = 0 ∧
      fderiv ℝ F (circleReductionSection y x) (I • η) = -b)
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hG : G.PosDef)
    (hw : ∀ u v, localDDC F (circleReductionSection y z) ![u,v] =
      2 * (star u ⬝ᵥ (G *ᵥ v)).im)
    (ht : ∀ v, localDDC F (circleReductionSection y z)
      ![η,fderiv ℝ (circleReductionSection y) z v] = 0) :
    (circleReductionMatrix G).PosDef ∧
    (∀ u v, localDDC (F ∘ circleReductionSection y + b • y) z ![u,v] =
      2 * (star u ⬝ᵥ (circleReductionMatrix G *ᵥ v)).im) ∧
    ∀ v, v ≠ 0 → 0 < localDDC (F ∘ circleReductionSection y + b • y) z ![v,I • v] := by
  obtain ⟨hp, he, hpos, _⟩ := circleReduction_metric _ G hG hw _
    (fderiv_circleReductionSection_succ (hy.differentiableAt two_ne_zero)) ht
  refine ⟨hp, fun u v ↦ ?_, fun v hv ↦ ?_⟩
  · rw [localDDC_circleReductionSection_apply b hy hF hd, he]
  · rw [localDDC_circleReductionSection_apply b hy hF hd]
    exact hpos v hv

assert_no_sorry LeanGeometry.Kahler.circleReductionMatrix
assert_no_sorry LeanGeometry.Kahler.circleHorizontalLift
assert_no_sorry LeanGeometry.Kahler.circleHorizontalLift_spec
assert_no_sorry LeanGeometry.Kahler.circleReductionMatrix_posDef
assert_no_sorry LeanGeometry.Kahler.det_eq_mul_circleReductionMatrix_det
assert_no_sorry LeanGeometry.Kahler.eq_circleHorizontalLift_add
assert_no_sorry LeanGeometry.Kahler.circleReduction_orbit_norm
assert_no_sorry LeanGeometry.Kahler.circleReduction_decomposition
assert_no_sorry LeanGeometry.Kahler.circleReduction_metric
