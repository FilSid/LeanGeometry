module

import LeanGeometry.KahlerRicciFlow.ChernFrame
import LeanGeometry.KahlerRicciFlow.KatoFrame
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise Manifold ContDiff

assert_no_sorry KAWA.pullThree
assert_no_sorry KAWA.traceTensorSquare_pullThree
assert_no_sorry KAWA.chernFrame
assert_no_sorry KAWA.chernFrame_center
assert_no_sorry KAWA.differentiableAt_chernFrame
assert_no_sorry KAWA.chernFrame_compatibility

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (J : M) (A : Fin n → M) : Fin n → M := pullThree J A
example {J : M} (h : IsUnit J.det) (G : M) (A : Fin n → M) :
    traceTensorSquare (Jᴴ * G * J) (Jᴴ * G * J) (pullThree J A) = traceTensorSquare G G A :=
  traceTensorSquare_pullThree h G A

noncomputable example (G : V → M) (x : V) : V → M := chernFrame G x
example (G : V → M) (x : V) : chernFrame G x x = 1 := chernFrame_center _ _
example (G : V → M) (x : V) : DifferentiableAt ℝ (chernFrame G x) x :=
  differentiableAt_chernFrame G x

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    let G := metricMatrix g e
    let J := chernFrame G z
    (fderiv ℝ J z v)ᴴ * G z + fderiv ℝ G z v + G z * fderiv ℝ J z v = 0 :=
  chernFrame_compatibility hg e hz v

-- The moving frame really kills the first variation of this metric.
example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix g e
    let J := chernFrame G z
    fderiv ℝ (fun y ↦ (J y)ᴴ * G y * J y) z = 0 :=
  fderiv_frame_eq_zero ((metricMatrix_smooth g e hz).differentiableAt (by simp))
    (differentiableAt_chernFrame _ _) (chernFrame_center _ _) (chernFrame_compatibility hg e hz)

end KAWA
