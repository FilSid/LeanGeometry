module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchVolumeMeasure
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler
open MeasureTheory KAWA Set Filter Complex MulAction
open scoped ContDiff Manifold Topology ComplexOrder ENNReal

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
local notation "dV" => (MeasureTheory.volume : Measure V)
local notation "Q" => P.B.normalPower

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

-- On the actual orbit chart each compact subset, including those meeting
-- the branch, has integrable density with the same sheet count.
example (z : P.U) {K : Set V} (hK : K ⊆ Q '' P.U) (hk : IsCompact K) :
    (P.coordinates ⟨C.proj z.val, mem_image_of_mem _ z.property⟩).val = Q z.val ∧
    (((dV).restrict P.U).withDensity
      (fun y ↦ ENNReal.ofReal (C.reducedMatrix y).det.re)).map Q =
      (r : ℝ≥0∞) • ((dV).restrict (Q '' P.U)).withDensity
        (fun b ↦ ENNReal.ofReal (Real.exp (P.logVolume b))) ∧
    LocallyIntegrableOn (fun b ↦ Real.exp (P.logVolume b)) (Q '' P.U) ∧
    IntegrableOn (fun b ↦ Real.exp (P.logVolume b)) K := by
  have hi := P.locallyIntegrableOn_exp_logVolume hh hp
  exact ⟨P.coordinates_proj z, P.map_normalPower_withDensity_det_reducedMatrix hh hp,
    hi, hi.integrableOn_compact_subset hK hk⟩

assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.map_normalPower_withDensity_det_reducedMatrix
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.locallyIntegrableOn_exp_logVolume
