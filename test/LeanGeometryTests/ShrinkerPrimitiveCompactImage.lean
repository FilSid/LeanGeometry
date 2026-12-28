module

import LeanGeometry.Bridges.Kahler.PrimitiveCompactImage
import Mathlib.Util.AssertNoSorry

/-! # Constancy of the limit on compact connected holomorphic images -/

open LeanGeometry.Kahler
open Filter Set KAWA Real Matrix Metric
open scoped Topology ContDiff Manifold

variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin m → ℂ) Y]
local notation "L" => (Fin 1 → ℂ)
local notation "D" => closedBall (0 : L) 2
local notation "W" => (Fin m → ℂ)
local notation "V" => (Fin n → ℂ)

example [CompactSpace Y] [PreconnectedSpace Y]
    (w : ↥(closedForms n X)) {U : ℝ → X → ℝ} {g : X → ℝ} {δ : ℝ → ℝ}
    (hU : TendstoLocallyUniformly U g atTop) (hg : Continuous g)
    (hδ : Tendsto δ atTop (𝓝 0)) (hn : ∀ s, 0 ≤ δ s)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ v : V,
        -(δ s * w.val e z ![v, Complex.I • v]) ≤
          localDDC (U s ∘ e.val.symm) z ![v, Complex.I • v])
    (i : Y → X) (hi : Continuous i)
    (hh : ∀ (d : Chart m Y) (e : Chart n X) z, z ∈ d.val.target →
      i (d.val.symm z) ∈ e.val.source → ContDiffAt ℂ 2 (e.val ∘ i ∘ d.val.symm) z)
    (y₁ y₂ : Y) :
    g (i y₁) = g (i y₂) :=
  eq_of_compact_holomorphic_image w hU hg hδ hn hd i hi hh y₁ y₂

assert_no_sorry LeanGeometry.Kahler.eq_of_compact_holomorphic_image
