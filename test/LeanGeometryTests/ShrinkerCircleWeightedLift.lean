module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedLift
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

-- A complementary test has the prescribed value everywhere on the chart.
example {K : Set Q} {φ : Q → ℝ} {T : E → E [⋀^Fin (m + m)]→L[ℝ] ℂ}
    (hK : IsCompact K) (hKD : K ⊆ C.V ∩ D.V) (hzero : ∀ b ∉ K, φ b = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.liftedOverlap D : Set E))
    (hT : ContDiffOn ℝ ∞ T (C.liftedOverlap D : Set E)) :
    ∃ θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
      ⇑θ = C.weightedLift φ T ∧ ∀ z ∈ C.U, θ z = φ (C.proj z) • T z := by
  obtain ⟨θ, he⟩ := C.exists_testFunction_weightedLift D hK hKD hzero hφ hT
  exact ⟨θ, he, fun z hz ↦ (congrFun he z).trans (C.weightedLift_apply φ T hz)⟩

assert_no_sorry weightedLift
assert_no_sorry weightedLift_apply
assert_no_sorry exists_testFunction_weightedLift

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set Filter
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "H" => (stabilizer Circle x.val)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

-- Recover the two equalities for independent use in finite sums.
example
    {K : Set Q} {φ : Q → ℝ} {T S : E → E [⋀^Fin (m + m)]→L[ℝ] ℂ}
    (hK : IsCompact K) (hV : K ⊆ C.V ∩ D.V) (hzero : ∀ b ∉ K, φ b = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.liftedOverlap D : Set E))
    (hψ : ContDiffOn ℝ ∞ (φ ∘ D.proj) (D.liftedOverlap C : Set E))
    (hT : ContDiffOn ℝ ∞ T (C.liftedOverlap D : Set E))
    (hS : ContDiffOn ℝ ∞ S (D.liftedOverlap C : Set E))
    (h₁ : ∀ (g : H) (z : E), z ∈ C.liftedOverlap D →
      T z = (T (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ))
    (h₂ : ∀ (g : stabilizer Circle x'.val) (z : E), z ∈ D.liftedOverlap C →
      S z = (S (D.ρ g z)).compContinuousLinearMap ((D.ρ g).restrictScalars ℝ))
    (he : ∀ (A : E → E) (z : E), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z → (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) →
      T z = (S (A z)).compContinuousLinearMap (fderiv ℝ A z)) :
    C.smoothRicciPairing (C.weightedLift φ T) = D.smoothRicciPairing (D.weightedLift φ S) ∧
    C.ramificationPairing (C.weightedLift φ T) = D.ramificationPairing (D.weightedLift φ S) := by
  have h := C.weightedLift_pairings_eq D hh hp hK hV hzero hφ hψ hT hS h₁ h₂ he
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

assert_no_sorry weightedLift_pairings_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
