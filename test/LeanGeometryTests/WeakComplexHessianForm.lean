module

import LeanGeometry.Bridges.Kahler.WeakComplexHessianForm
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationRatio
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeakRicci
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open KAWA MeasureTheory
open ContinuousAlternatingMap (pairedWedge pairedWedge_apply)

local notation "μ₀" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "V" => (Fin (m + 1) → ℂ)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

example {k : ℕ} {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hm : Set.MapsTo C.proj (tsupport φ) D.V) (A : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin (2 + k) → V) :
    let W := fun z ↦ pairedWedge μ₀ (μ₀).continuous₂ (localDDC φ z) A v
    Integrable (fun z ↦ Real.log (C.ramificationDensity (C.proj z)) • W z) ∧
    Integrable (fun z ↦ Real.log (D.ramificationDensity (C.proj z)) • W z) ∧
    (∫ z, Real.log (D.ramificationDensity (C.proj z)) • W z) =
      ∫ z, Real.log (C.ramificationDensity (C.proj z)) • W z :=
  integral_smul_pairedWedge_localDDC_eq
    (C.integral_log_ramificationDensity_eq_on_overlap D hh hp hφ hc hs hm) A v

end LeanGeometry.Kahler

assert_no_sorry LeanGeometry.Kahler.integral_smul_pairedWedge_localDDC_eq

assert_no_sorry LeanGeometry.Kahler.integral_smul_testDDC_eq

namespace LeanGeometry.Kahler

open KAWA MeasureTheory
open ContinuousAlternatingMap (pairedWedge pairedWedge_apply)

variable {n k : ℕ}
local notation "E" => (Fin n → ℂ)
local notation "μ₀" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

open TopologicalSpace TestFunction
open scoped Distributions

example {Ω : Opens E} {f : E → ℝ} (φ : 𝓓(Ω, ℝ)) (W : E [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ a b : E, Integrable (fun z ↦ f z * localDDC φ z ![a,b]) ∧
      (∫ z, f z * localDDC φ z ![a,b]) = W ![a,b])
    (A : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 2) → E) :
    let ψ := postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ A) φ
    Integrable (fun z ↦ f z • testDDC Ω k ψ z v) ∧
    (∫ z, f z • testDDC Ω k ψ z v) =
      pairedWedge μ₀ (μ₀).continuous₂ W A (v ∘ Fin.cast (Nat.add_comm 2 k)) := by
  dsimp only
  simp_rw [testDDC_smul_const]
  exact integral_smul_pairedWedge_localDDC (W := W) h A (v ∘ Fin.cast (Nat.add_comm 2 k))

example {Ω : Opens E} {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (φ : 𝓓(Ω, ℝ))
    (A : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 2) → E) :
    let ψ := postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ A) φ
    let w := v ∘ Fin.cast (Nat.add_comm 2 k)
    Integrable (fun z ↦ f z • testDDC Ω k ψ z v) ∧
    Integrable (fun z ↦ φ z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC f z) A w) ∧
    (∫ z, f z • testDDC Ω k ψ z v) =
      ∫ z, φ z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC f z) A w := by
  dsimp only
  simp_rw [testDDC_smul_const]
  exact integral_smul_pairedWedge_localDDC_eq_integral (W := localDDC f)
    (integral_mul_localDDC_of_contDiffOn Ω.isOpen hf (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport φ.tsupport_subset) A (v ∘ Fin.cast (Nat.add_comm 2 k))

assert_no_sorry integral_smul_pairedWedge_localDDC
assert_no_sorry integral_smul_pairedWedge_localDDC_eq_integral
assert_no_sorry integral_smul_testDDC_eq_integral_pairedWedge

end LeanGeometry.Kahler
