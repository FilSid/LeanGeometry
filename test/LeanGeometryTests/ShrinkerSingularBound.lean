module

import LeanGeometry.Geometry.Kahler.SingularBound
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Filter Set Topology
open scoped Manifold ContDiff

variable {n s : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → ℂ) X] {j : X → Y}
local notation "V" => (Fin n → ℂ)

example [T2Space Y] [LocallyCompactSpace Y]
    (hj : IsEmbedding j) {o : Y}
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (hc : Continuous h) (hr : ∀ y, h y ≠ 0 ↔ y ∈ range j)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((h ∘ j) ∘ e.val.symm) z)
    {u : Y → Fin s → ℂ} (hu : Continuous u) (hn : s + 1 < n)
    (hu' : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((u ∘ j) ∘ e.val.symm) z)
    (hfin : {y | y ∉ range j ∧ u y = u o}.Finite)
    {U : Set Y} (ho : U ∈ 𝓝 o) (p : X → ℝ) (hp : ContinuousOn p (j ⁻¹' U))
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → j (e.val.symm z) ∈ U →
      ContDiffAt ℝ 2 (p ∘ e.val.symm) z ∧ ∀ v : V, v ≠ 0 →
        0 < localDDC (p ∘ e.val.symm) z ![v, Complex.I • v]) :
    ∃ D : ℝ, ∀ᶠ y in 𝓝 o, ∀ x, j x = y → p x ≤ D := by
  exact boundedAbove_of_finite_singular_fiber hj h hc hr hh hu hn hu' hfin ho p hp hd

assert_no_sorry LeanGeometry.Kahler.boundedAbove_of_finite_singular_fiber
