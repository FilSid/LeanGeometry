module

import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerTransition
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler KAWA Filter Set MulAction
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : hw.CircleQuotientChart u hgen t x'}
    {L M : Submodule ℂ (Fin m → ℂ)} (P : C.BranchPowerChart L) (R : D.BranchPowerChart M)

local notation "V" => (Fin m → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "K" => 𝓘(ℂ, V)

noncomputable example : OpenPartialHomeomorph Q V := P.chart

example {q : Q} (hq : q ∈ C.proj '' P.U) :
    P.chart.source = C.proj '' P.U ∧ P.chart.target = P.B.normalPower '' P.U ∧
      P.chart q = (P.coordinates ⟨q, hq⟩).val :=
  ⟨P.chart_source, P.chart_target, P.chart_apply hq⟩

example {z v : V} (hz : z ∈ P.U) (hv : v ∈ R.U) (he : C.proj z = D.proj v) :
    P.chart (C.proj z) = P.B.normalPower z ∧
      P.chart.symm (P.B.normalPower z) = C.proj z ∧
      (P.chart.symm.trans R.chart).source =
        P.B.normalPower '' (P.U ∩ C.proj ⁻¹' (D.proj '' R.U)) ∧
      (P.chart.symm.trans R.chart) (P.B.normalPower z) = R.B.normalPower v :=
  ⟨P.chart_proj hz, P.chart_symm_normalPower hz, P.chart_change_source R,
    P.chart_change_normalPower R hz hv he⟩

variable (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
    (fun b : X ↦ g • b))

include hh

example :
    AnalyticOnNhd ℂ (P.chart.symm.trans R.chart) (P.chart.symm.trans R.chart).source ∧
      P.chart.symm.trans R.chart ∈ contDiffGroupoid ω K ∧
      IsLocalDiffeomorphOn K K ω (P.chart.symm.trans R.chart) (P.chart.symm.trans R.chart).source :=
  ⟨P.analyticOnNhd_chart_change R hh, P.chart_change_mem_contDiffGroupoid R hh,
    P.isLocalDiffeomorphOn_chart_change R hh⟩

-- The same orbit in both ordinary coordinate systems, including the branch.
private theorem analytic_change_at_orbit {q : Q} (hp : q ∈ C.proj '' P.U)
    (hr : q ∈ D.proj '' R.U) :
    let T := P.chart.symm.trans R.chart
    let p := (P.coordinates ⟨q, hp⟩).val
    let v := (R.coordinates ⟨q, hr⟩).val
    p ∈ T.source ∧ v ∈ T.target ∧ T p = v ∧ T.symm v = p ∧
      AnalyticAt ℂ T p ∧ AnalyticAt ℂ T.symm v ∧ (fderiv ℂ T p).IsInvertible := by
  dsimp only
  rw [← P.chart_apply hp, ← R.chart_apply hr]
  have hp' : q ∈ P.chart.source := hp
  have hr' : q ∈ R.chart.source := hr
  have hs : P.chart q ∈ (P.chart.symm.trans R.chart).source :=
    ⟨P.chart.map_source hp', by
      change P.chart.symm (P.chart q) ∈ R.chart.source
      rwa [P.chart.left_inv hp']⟩
  have ht : R.chart q ∈ (R.chart.symm.trans P.chart).source :=
    ⟨R.chart.map_source hr', by
      change R.chart.symm (R.chart q) ∈ P.chart.source
      rwa [R.chart.left_inv hr']⟩
  have hd := (P.isLocalDiffeomorphOn_chart_change R hh ⟨_, hs⟩).isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at hd
  exact ⟨hs, ht, congrArg R.chart (P.chart.left_inv hp'), congrArg P.chart (R.chart.left_inv hr'),
    P.analyticOnNhd_chart_change R hh _ hs, R.analyticOnNhd_chart_change P hh _ ht, hd⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.chart
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.chart_source
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.chart_target
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.chart_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.chart_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.chart_symm_normalPower
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.chart_change_source
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.chart_change_normalPower
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.analyticOnNhd_chart_change
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.chart_change_mem_contDiffGroupoid
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.isLocalDiffeomorphOn_chart_change
assert_no_sorry analytic_change_at_orbit
