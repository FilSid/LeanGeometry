module

import LeanGeometry.Geometry.Kahler.GradientLimit
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Filter Set Metric Topology
open scoped ContDiff NNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

example (w : ↥(closedForms n X))
    {c : X → ℝ} (hc : Continuous c) (hn : ∀ x, 0 ≤ c x)
    {F : ℝ → X → ℝ} (hf : ∀ t, Continuous (F t)) (hmono : ∀ x, Antitone (fun t ↦ F t x))
    (hpos : ∀ t x, 0 ≤ F t x)
    (hd : ∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target →
      DifferentiableAt ℝ (F t ∘ e.val.symm) z ∧ ∀ v : V,
      fderiv ℝ (F t ∘ e.val.symm) z v ^ 2 ≤ c (e.val.symm z) * w.val e z ![v,Complex.I • v]) :
    ∃ G : X → ℝ, Continuous G ∧ TendstoLocallyUniformly F G atTop ∧
      (∀ x, 0 ≤ G x ∧ ∀ t, G x ≤ F t x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ ball z r ⊆ e.val.target ∧
          LipschitzOnWith K (G ∘ e.val.symm) (ball z r) ∧
          ∀ t : ℝ, 0 ≤ t → LipschitzOnWith K (F t ∘ e.val.symm) (ball z r) := by
  exact exists_limit_of_chart_estimate w hc hn hf hmono hpos hd

assert_no_sorry LeanGeometry.Kahler.exists_limit_of_chart_estimate
