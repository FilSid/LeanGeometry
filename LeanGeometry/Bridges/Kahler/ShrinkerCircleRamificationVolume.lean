module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchVolume
public import LeanGeometry.Bridges.Kahler.PoincareLelongRamification
import LeanGeometry.Geometry.Complex.ReflectionInvariant
import LeanGeometry.Geometry.Complex.LogJacobian
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Comparison of the full ramification potential with coarse log volume

On a power chart, only the marked hyperplane can meet the chart. Use
its actual normal coordinate in the full sum. The remaining factors
give a holomorphic unit on the whole power chart, including the branch.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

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

include P in
/-- Isolation of the sheets prevents every other reflecting hyperplane
from meeting this power chart. -/
theorem notMem_other_reflectingHyperplane
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes)
    {L : Submodule ℂ V} (hL : letI := C.finite
      L ∈ (σ).reflectingHyperplanes) (hne : L ≠ D)
    {z : V} (hz : z ∈ P.U) : z ∉ L := by
  let := C.finite
  obtain ⟨g, hg, rfl⟩ := (σ).mem_reflectingHyperplanes.mp hL
  intro h
  have he : C.ρ g z = z := h
  have hk := P.isolated g z hz (by rwa [he])
  refine hne ((σ).fixedSubmodule_eq_of_mem_reflectingHyperplanes hD ?_
    ((mem_linearFixingSubgroup C.ρ).mp hk))
  intro htop
  rw [LinearMap.fixedSubmodule_eq_top_iff.2 htop] at hg
  simp only [Module.finrank_zero_of_subsingleton, zero_ne_one] at hg

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1 + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

local notation "q" => P.B.normalPower

include hh hp

/-- In a lifted coordinate, the logarithmic coefficient is r−1.
The two representatives agree even at zeros by the log convention. -/
theorem logVolume_normalPower_eq {z : V} (hz : z ∈ P.U) :
    P.logVolume (q z) = Real.log (C.reducedMatrix z).det.re -
      Real.log ((r : ℝ) ^ 2) - ((r : ℝ) - 1) * Real.log (normSq (P.B.e z).1) := by
  let := C.finite
  rw [logVolume, P.logVolumeRemainder_normalPower hh hp hz, P.B.map_normalPower]
  simp only [map_pow, Real.log_pow]
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

/-- The lifted volume potential and the full ramification potential
differ by a constant and the logarithm of a holomorphic unit.
A single choice works for all points and tests in the power chart. -/
theorem exists_ramificationPotential_logVolume
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    letI := C.finite
    ∃ (B : ∀ L : ↥((σ).reflectingHyperplanes), ReflectionCoordinates C.ρ L.val)
        (g : V → ℂ), B ⟨D, hD⟩ = P.B ∧ AnalyticOnNhd ℂ g Set.univ ∧
      ∀ z ∈ P.U, g z ≠ 0 ∧ localDDC (fun a ↦ Real.log (normSq (g a))) z = 0 ∧
        -Real.log (C.reducedMatrix z).det.re + ramificationPotential C.ρ B z =
          -P.logVolume (q z) - Real.log ((r : ℝ) ^ 2) + Real.log (normSq (g z)) := by
  classical
  let := C.finite
  let I := ↥((σ).reflectingHyperplanes)
  let d : I := ⟨D, hD⟩
  let B : ∀ L : I, ReflectionCoordinates C.ρ L.val :=
    Function.update (ramificationCoordinates C.ρ C.injective) d P.B
  have hB : B d = P.B := Function.update_self _ _ _
  let s := Finset.univ.erase d
  let g := fun z : V ↦ ∏ L ∈ s, ((B L).e z).1 ^ (Nat.card (linearFixingSubgroup C.ρ L.val) - 1)
  have ha : AnalyticOnNhd ℂ g Set.univ := by
    intro z _
    refine Finset.analyticAt_fun_prod _ fun L _ ↦ ?_
    exact (((ContinuousLinearMap.fst ℂ ℂ L.val).comp
      (B L).e.toContinuousLinearMap).analyticAt z).pow _
  refine ⟨B, g, hB, ha, ?_⟩
  intro z hz
  have hne (L : I) (hL : L ∈ s) : ((B L).e z).1 ≠ 0 := by
    rw [Ne, (B L).fst_eq_zero_iff]
    exact P.notMem_other_reflectingHyperplane hD L.property
      (fun he ↦ (Finset.mem_erase.mp hL).1 (Subtype.ext he)) hz
  have hn : g z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun L hL ↦ pow_ne_zero _ (hne L hL)
  refine ⟨hn, extDeriv_dC_log_normSq_zero (ha z (mem_univ _)).contDiffAt hn, ?_⟩
  have he : Real.log (normSq (g z)) = ∑ L ∈ s,
      ((Nat.card (linearFixingSubgroup C.ρ L.val) : ℝ) - 1) * Real.log (normSq ((B L).e z).1) := by
    unfold g
    rw [map_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [map_pow, Real.log_pow, Nat.cast_sub Nat.card_pos, Nat.cast_one]
    · exact fun L hL ↦ normSq_eq_zero.not.mpr (pow_ne_zero _ (hne L hL))
  rw [ramificationPotential, ← Finset.add_sum_erase _ _ (Finset.mem_univ d),
    hB, P.logVolume_normalPower_eq hh hp hz, he]
  change -_ + (((r : ℝ) - 1) * _ + _) = _
  ring

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart
