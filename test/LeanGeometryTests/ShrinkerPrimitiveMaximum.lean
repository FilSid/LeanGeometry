module

import LeanGeometry.Geometry.Kahler.PrimitiveMaximum
import Mathlib.Util.AssertNoSorry

/-! # Propagation of a maximum to the center of the complex disk -/

open LeanGeometry.Kahler
open Filter Set KAWA Real Matrix Metric
open scoped Topology ContDiff

local notation "L" => (Fin 1 → ℂ)
local notation "D" => closedBall (0 : L) 2

example {F : ℝ → L → ℝ} {g M : L → ℝ} {δ : ℝ → ℝ}
    (hlim : TendstoUniformlyOn F g atTop D) (hd : ∀ s z, z ∈ D → ContDiffAt ℝ 2 (F s) z)
    (hM : ContinuousOn M D) (hδ : Tendsto δ atTop (𝓝 0)) (hn : ∀ s, 0 ≤ δ s)
    (hb : ∀ s z, z ∈ D → -(δ s * M z) ≤ localDDC (F s) z ![1, Complex.I • 1])
    (hmax : IsMaxOn g D 1) :
    g 0 = g 1 :=
  eq_center_of_levi_limit hlim hd hM hδ hn hb hmax

assert_no_sorry LeanGeometry.Kahler.eq_center_of_levi_limit
