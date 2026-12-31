module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchRicci
import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler
section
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

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1 + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

local notation "q" => P.B.normalPower

include hh hp

example : LocallyIntegrableOn P.logVolume (q '' P.U) :=
  P.locallyIntegrableOn_logVolume hh hp

example
    {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ q '' P.U) (a b : V) :
    Integrable (fun y ↦ -P.logVolume y * localDDC φ y ![a,b]) ∧
    Integrable (fun z ↦ φ (q z) * C.reducedRicci z ![P.B.normalAdjugate z a,P.B.normalAdjugate z b]) ∧
    (∫ y, -P.logVolume y * localDDC φ y ![a,b]) =
      2 * Real.pi * (1 - 1 / (r : ℝ)) * P.B.hyperplaneIntegral φ a b +
        (r : ℝ)⁻¹ * ∫ z, φ (q z) * C.reducedRicci z ![P.B.normalAdjugate z a,P.B.normalAdjugate z b] :=
  P.integral_neg_logVolume_mul_localDDC_of_eq hh hp (fun _ _ ↦ rfl) hφ hc hs a b

end

open KAWA MeasureTheory Filter Set MulAction
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1 + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1 + 1) X)}
local notation "V" => (Fin (m + 1) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin (m + 1 + 1) → ℂ), X; ℝ⟯

-- Fix the circle once, and choose the family before choosing a divisor,
-- its branch coordinates, test function or pair of directions.
example [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    {f : FunR} (hs : IsKahlerRicciShrinker w f 1) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR)
        (hgen : ∀ (b : X) (q : Chart (m + 1 + 1) X), b ∈ q.val.source →
          HasDerivAt (fun s ↦ q.val (Circle.exp s • b))
            (Complex.I • hs.positive.chartGradient u q (q.val b)) 0),
      FaithfulSMul Circle X ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ, t ∈ range u ∧
        ∀ x : hs.positive.circleLevel u hgen t, ∃ C : hs.positive.CircleQuotientChart u hgen t x,
          ∀ (D : Submodule ℂ V) (P : C.BranchPowerChart D),
            let r := Nat.card (linearFixingSubgroup C.ρ D)
            let q := P.B.normalPower
            let F := fun z : V ↦ C.reducedForm t z -
              t • deriv (fun s ↦ C.reducedForm s z) t + localDDC (C.ricciCorrection f) z
            ∀ {φ : V → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ q '' P.U →
              ∀ v b : V,
                (∫ y, -P.logVolume y * localDDC φ y ![v,b]) =
                  2 * Real.pi * (1 - 1 / (r : ℝ)) * P.B.hyperplaneIntegral φ v b +
                    (r : ℝ)⁻¹ * ∫ z, φ (q z) * F z
                      ![P.B.normalAdjugate z v,P.B.normalAdjugate z b] := by
  obtain ⟨act, hc, u, hgen, heff, hhol, hf, hp, hm, _, _, _, _, hr, δ, hδ, hreg⟩ :=
    hs.exists_regular_hamiltonian_circle
  refine ⟨act, hc, u, hgen, heff, δ, hδ, fun t ht ↦ ⟨hr t ht.1, fun x ↦ ?_⟩⟩
  obtain ⟨C, _, h⟩ :=
    hs.positive.exists_circleQuotientChart_branchRicci u hgen hs hhol hf hm hp t (hreg t ht).1 x
  refine ⟨C, ?_⟩
  intro D P r q F φ hφ hc' hU v b
  have hψ : hs.positive.circleRicciCorrection u hgen f hhol hf hp t (hreg t ht).1 ∘ C.proj =
      C.ricciCorrection f := funext (C.circleRicciCorrection_proj f hhol hf hp (hreg t ht).1)
  simpa only [hψ, one_smul, one_mul, F, q, r] using
    ((h D P).2.2.2 hφ hc' hU v b).2.2

open LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart
assert_no_sorry locallyIntegrableOn_logVolume
assert_no_sorry integral_neg_logVolume_mul_localDDC_of_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_circleQuotientChart_branchRicci
