module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBoundedExtension
import Mathlib.Analysis.Analytic.Constructions
import LeanGeometry.Geometry.Complex.AnalyticGermCancellation
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology
open KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example {z : E} (hz : z ∈ C.U) {h f : Q → ℂ} {M : ℝ}
    (hh : AnalyticAt ℂ (h ∘ C.proj) z) (hf : AnalyticAt ℂ (f ∘ C.proj) z)
    (hn : ¬ (∀ᶠ q in 𝓝 (C.proj z), h q = 0))
    (hb : ∀ᶠ q in 𝓝 (C.proj z), h q ≠ 0 → ‖f q / h q‖ ≤ M) :
    ∃ a : Q → ℂ, AnalyticAt ℂ (a ∘ C.proj) z ∧
      ∀ᶠ q in 𝓝 (C.proj z), f q = a q * h q := by
  rw [← C.map_nhds_proj hz, eventually_map] at hb
  obtain ⟨a, ha, he, -⟩ := C.exists_analyticAt_comp_proj_of_bounded_off_zero hz
    (f := fun q ↦ f q / h q) (M := M) hh hn (by
      filter_upwards [hh.eventually_analyticAt, hf.eventually_analyticAt, hb] with y hy hy' hby hne
      exact ⟨hy'.div hy hne, hby hne⟩)
  refine ⟨a, ha, ?_⟩
  rw [← C.map_nhds_proj hz, eventually_map] at he hn ⊢
  refine eventuallyEq_of_analyticAt_of_eq_off_zero hh hn hf (ha.mul hh) ?_
  filter_upwards [he] with y hy hne
  exact ((eq_div_iff hne).mp (hy hne)).symm

assert_no_sorry exists_analyticAt_comp_proj_of_bounded_off_zero
assert_no_sorry exists_analyticAt_all_charts_of_bounded_off_zero

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
