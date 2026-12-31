module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationVolume
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchMeasure
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler
open KAWA Set Filter Complex MulAction MeasureTheory
open scoped ContDiff Manifold Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1 + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1 + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1 + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1 + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (P : C.BranchPowerChart D)

local notation "V" => (Fin (m + 1) → ℂ)
local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))

local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V C.ρ)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1 + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

local notation "q" => P.B.normalPower

include hh hp

example {z : V} (hz : z ∈ P.U) : P.logVolume (q z) =
    Real.log (C.reducedMatrix z).det.re - Real.log ((r : ℝ) ^ 2) -
      ((r : ℝ) - 1) * Real.log (normSq (P.B.e z).1) :=
  P.logVolume_normalPower_eq hh hp hz

omit hh hp in
example (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) {L : Submodule ℂ V} (hL : letI := C.finite
    L ∈ (σ).reflectingHyperplanes) (hne : L ≠ D) {z : V} (hz : z ∈ P.U) : z ∉ L :=
  P.notMem_other_reflectingHyperplane hD hL hne hz

-- At almost every point of the divisor, choose the actual orbit chart
-- inside a prescribed neighborhood, then compare the full potential.
example (μ : Measure D) [μ.IsAddHaarMeasure]
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    letI := C.finite
    ∀ᵐ z ∂μ, z.val ∈ C.U → Nat.card (orbitStabilizer (C.proj z.val)) = r ∧
      ∀ W ∈ 𝓝 z.val, ∃ P' : C.BranchPowerChart D, z.val ∈ P'.U ∧ P'.U ⊆ W ∧
        ∃ (B : ∀ L : ↥((σ).reflectingHyperplanes), ReflectionCoordinates C.ρ L.val)
            (g : V → ℂ), B ⟨D, hD⟩ = P'.B ∧ AnalyticOnNhd ℂ g Set.univ ∧
          ∀ b ∈ P'.U, g b ≠ 0 ∧ localDDC (fun a ↦ Real.log (normSq (g a))) b = 0 ∧
            -Real.log (C.reducedMatrix b).det.re + ramificationPotential C.ρ B b =
              -P'.logVolume (P'.B.normalPower b) - Real.log ((r : ℝ) ^ 2) +
                Real.log (normSq (g b)) := by
  let := C.finite
  filter_upwards [C.ae_exists_branchPowerChart D μ hD] with z hz hu
  obtain ⟨hr, -, he⟩ := hz hu
  refine ⟨hr, fun W hW ↦ ?_⟩
  obtain ⟨P', h₁, h₂, -⟩ := he W hW
  exact ⟨P', h₁, h₂, P'.exists_ramificationPotential_logVolume hh hp hD⟩

open LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart
assert_no_sorry notMem_other_reflectingHyperplane
assert_no_sorry logVolume_normalPower_eq
assert_no_sorry exists_ramificationPotential_logVolume
