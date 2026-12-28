module

import LeanGeometry.Geometry.Kahler.ChartLift
import Mathlib.Util.AssertNoSorry

open KAWA Filter LeanGeometry.Kahler
open scoped ContDiff Topology

variable {n d : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "W" => (Fin d → ℂ)

example (p : X → W) (e : Chart n X) {x : X}
    (hx : x ∈ e.val.source) (hp : ContDiffAt ℂ ω (p ∘ e.val.symm) (e.val x)) :
    (∃ l : W → V, ContDiffAt ℂ ω l (p x) ∧ (l ∘ p) =ᶠ[𝓝 x] e.val) ↔
      Function.Injective (fderiv ℂ (p ∘ e.val.symm) (e.val x)) :=
  chartLift_iff_injective_fderiv p e hx hp

example (p : Y → W) (j : X → Y)
    (hchart : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z) :
    (∀ (e : Chart n X) x, x ∈ e.val.source →
      ∃ l : W → V, ContDiffAt ℂ ω l (p (j x)) ∧ (l ∘ p ∘ j) =ᶠ[𝓝 x] e.val) ↔
    (∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Injective (fderiv ℂ ((p ∘ j) ∘ e.val.symm) z)) := by
  constructor
  · intro h e z hz
    have hx := e.val.map_target hz
    have hi := (chartLift_iff_injective_fderiv (p ∘ j) e hx
      (hchart e _ (e.val.map_source hx))).mp (h e _ hx)
    rwa [e.val.right_inv hz] at hi
  · intro h e x hx
    exact (chartLift_iff_injective_fderiv (p ∘ j) e hx
      (hchart e _ (e.val.map_source hx))).mpr (h e _ (e.val.map_source hx))

assert_no_sorry LeanGeometry.Kahler.chartLift_iff_injective_fderiv
