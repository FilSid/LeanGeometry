module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationChange
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter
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
local notation "H" => (stabilizer Circle x.val)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y) (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    {θ : 𝓓(C.liftedOverlap D, (Fin (m + 1) → ℂ) [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    {η : 𝓓(D.liftedOverlap C, (Fin (m + 1) → ℂ) [⋀^Fin (m + m)]→L[ℝ] ℂ)}
    (hC : ∀ a ∈ C.liftedOverlap D, DifferentiableAt ℝ (P ∘ C.proj) a)
    (hD : ∀ a ∈ D.liftedOverlap C, DifferentiableAt ℝ (P ∘ D.proj) a)
    (hθ : ∀ a ∈ C.liftedOverlap D, θ a =
      (R (P (C.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) a))
    (hη : ∀ a ∈ D.liftedOverlap C, η a =
      (R (P (D.proj a))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) a))


open MeasureTheory

open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
local notation "G" => (stabilizer Circle x'.val)

-- On two lifts of one ambient form, compare both contributions separately.
include hC hD hθ hη in
example [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun y : X ↦ g • y) q b u v = w.val q b ![u, v])
    (v : Fin (m + m + 2) → E) :
    let b := v ∘ Fin.cast (Nat.add_comm 2 (m + m))
    ((Nat.card H : ℝ)⁻¹ • (∫ z, pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (θ z) b) =
    (Nat.card G : ℝ)⁻¹ • ∫ z, pairedWedge μ (μ).continuous₂ (D.reducedRicci z) (η z) b) ∧
    letI := C.finite
    letI := D.finite
    let B := ramificationCoordinates C.ρ C.injective
    let B' := ramificationCoordinates D.ρ D.injective
    (Nat.card H : ℝ)⁻¹ •
      (∑ d, ((Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ) - 1) •
        ∫ p : Fin m → ℂ, θ ((B d).tangentEquiv.symm p : E)
          (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E))) =
    (Nat.card G : ℝ)⁻¹ •
      (∑ d, ((Nat.card (linearFixingSubgroup D.ρ d.val) : ℝ) - 1) •
        ∫ p : Fin m → ℂ, η ((B' d).tangentEquiv.symm p : E)
          (fun i ↦ ((B' d).tangentEquiv.symm (complexFrame m i) : E))) := by
  have h₁ := C.testForm_pullback_action D P R hC hθ
  have h₂ := D.testForm_pullback_action C P R hD hη
  have ht : ∀ (A : E → E) (z : E), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z → (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) →
      θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
    intro A z hz ha hd he
    have hd' : ContDiffAt ℂ 2 A z := hd.contMDiffAt.contDiffAt.of_le (by simp)
    exact C.testForm_pullback_transition D P R hD hθ hη hz ha
      ((hd'.restrict_scalars ℝ).differentiableAt two_ne_zero) he
  exact ⟨C.inv_card_smul_integral_pairedWedge_reducedRicci_eq D hh hp h₁ h₂ ht v,
    C.inv_card_smul_sum_integral_ramification_eq D hh hp h₁ h₂ ht⟩

assert_no_sorry inv_card_smul_integral_pairedWedge_reducedRicci_eq
assert_no_sorry inv_card_smul_sum_integral_ramification_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
