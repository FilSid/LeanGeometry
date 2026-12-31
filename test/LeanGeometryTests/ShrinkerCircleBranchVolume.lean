module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchVolume
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler
open KAWA Set Filter Complex MulAction
open scoped ContDiff Manifold Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin m → ℂ)}
    (P : C.BranchPowerChart D)

local notation "V" => (Fin m → ℂ)
local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))

example (z : P.U) :
    (P.coordinates ⟨C.proj z.val, mem_image_of_mem _ z.property⟩).val =
      P.B.normalPower z.val ∧ IsOpen (P.B.normalPower '' P.U) :=
  ⟨P.coordinates_proj z, P.isOpen_image_normalPower⟩

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

example {z : V} (hz : z ∈ P.U) :
    ContinuousOn P.logVolumeRemainder (P.B.normalPower '' P.U) ∧
    ContDiffAt ℝ ∞ (P.logVolumeRemainder ∘ P.B.normalPower) z ∧
    P.logVolumeRemainder (P.B.normalPower z) =
      Real.log (C.reducedMatrix z).det.re - Real.log ((r : ℝ) ^ 2) :=
  ⟨P.continuousOn_logVolumeRemainder hh hp,
    P.contDiffAt_logVolumeRemainder_comp hh hp hz,
    P.logVolumeRemainder_normalPower hh hp hz⟩

-- Both the Jacobian transformation and the logarithmic decomposition
-- refer to the same image of the original level orbit.
example (z : P.U) (hne : (P.B.e z.val).1 ≠ 0) :
    let b := (P.coordinates ⟨C.proj z.val, mem_image_of_mem _ z.property⟩).val
    let J := normSq (fderiv ℂ P.B.normalPower z.val).toLinearMap.det
    Real.exp (P.logVolume b) * J = (C.reducedMatrix z.val).det.re ∧
    P.logVolume b = Real.log (C.reducedMatrix z.val).det.re - Real.log J ∧
    P.logVolume b = P.logVolumeRemainder b -
      (1 - 1 / (r : ℝ)) * Real.log (normSq (P.B.e b).1) := by
  dsimp only
  rw [P.coordinates_proj z]
  exact ⟨P.exp_logVolume_mul_normSq_det hh hp z.property hne,
    P.logVolume_normalPower hh hp z.property hne, rfl⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.coordinates
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.coordinates_proj
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.isOpen_image_normalPower
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.logVolumeRemainder
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.logVolume
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.logVolumeRemainder_normalPower
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.contDiffAt_logVolumeRemainder_comp
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.continuousOn_logVolumeRemainder
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.logVolume_normalPower
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.exp_logVolume_mul_normSq_det
