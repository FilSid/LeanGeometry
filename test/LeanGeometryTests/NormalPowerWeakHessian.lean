module

import LeanGeometry.Bridges.Kahler.NormalPowerWeakHessian
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchVolume
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler MeasureTheory KAWA Complex Set
open scoped ContDiff Manifold

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

example {f φ : V → ℝ} (hf : ContinuousOn f (tsupport φ)) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (u v : V) :
    Integrable (fun z ↦ f z * localDDC φ z ![u,v]) :=
  integrable_mul_localDDC_of_continuousOn hf hφ hc u v

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin m → ℂ)}
    (P : C.BranchPowerChart D)

local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp
local notation "q" => P.B.normalPower

example {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ q '' P.U) (a b : V) :
    Integrable (fun y ↦ P.logVolumeRemainder y * localDDC φ y ![a,b]) ∧
    Integrable (fun z ↦ φ (q z) * localDDC (P.logVolumeRemainder ∘ q) z
      ![P.B.normalAdjugate z a,P.B.normalAdjugate z b]) ∧
    (r : ℝ) * (∫ y, P.logVolumeRemainder y * localDDC φ y ![a,b]) =
      ∫ z, φ (q z) * localDDC (P.logVolumeRemainder ∘ q) z
        ![P.B.normalAdjugate z a,P.B.normalAdjugate z b] := by
  let := C.finite
  exact P.B.integral_mul_localDDC_normalPower P.isOpen_U P.invariant
    (P.continuousOn_logVolumeRemainder hh hp)
    (fun _ hz ↦ ((P.contDiffAt_logVolumeRemainder_comp hh hp hz).of_le (by simp)).contDiffWithinAt)
    hφ hc hs a b

assert_no_sorry LeanGeometry.Kahler.integrable_mul_localDDC_of_continuousOn
assert_no_sorry LeanGeometry.ReflectionCoordinates.integral_mul_localDDC_normalPower
