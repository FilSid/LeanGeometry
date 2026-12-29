module

import LeanGeometry.Geometry.Complex.HolomorphicChartLimit
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter
open scoped ContDiff Topology

variable {n m : ℕ} {X Y ι : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]

example {l : Filter ι} [l.NeBot] {F : ι → X → Y} {R : X → Y}
    (hc : Continuous R)
    (ht : ∀ x, Tendsto (fun a : ι × X ↦ F a.1 a.2) (l ×ˢ 𝓝 x) (𝓝 (R x)))
    (e : Chart n X) (q : Chart m Y)
    (hd : ∀ᶠ i in l, ∀ y ∈ e.val.target, F i (e.val.symm y) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ F i ∘ e.val.symm) y)
    {z} (hz : z ∈ e.val.target) (hq : R (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℂ ω (q.val ∘ R ∘ e.val.symm) z ∧
    ∀ v, Tendsto (fun i ↦ fderiv ℂ (q.val ∘ F i ∘ e.val.symm) z v) l
      (𝓝 (fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v)) :=
  holomorphic_chart_limit hc ht e q hd hz hq

assert_no_sorry holomorphic_chart_limit
