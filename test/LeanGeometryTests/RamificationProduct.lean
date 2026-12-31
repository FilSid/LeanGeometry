module

import LeanGeometry.Bridges.Kahler.RamificationProduct
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeakRicci
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler MeasureTheory KAWA Complex
open scoped ContDiff Manifold

variable {m : ℕ}
local notation "V" => (Fin (m + 1) → ℂ)

section

variable {H : Type*} [Group H] [Finite H] (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
    (B : ∀ D : ↥((ContRepresentation.toRepresentation ℂ H
      (Fin (m + 1) → ℂ) ρ).reflectingHyperplanes), ReflectionCoordinates ρ D.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V ρ)
local notation "𝒜" => (Representation.reflectingHyperplanes σ)

example (z : V) :
    ramificationProduct ρ B z =
      (∏ D : 𝒜, ((B D).e z).1 ^ (Nat.card (linearFixingSubgroup ρ D.val) - 1)) ∧
    AnalyticAt ℂ (ramificationProduct ρ B) z ∧
    (ramificationProduct ρ B z = 0 ↔ ∃ D : 𝒜, z ∈ D.val) :=
  ⟨rfl, analyticAt_ramificationProduct ρ B z, ramificationProduct_eq_zero_iff ρ B z⟩

example (z : V) (hz : ∀ D : 𝒜, z ∉ D.val) :
    Real.log (normSq (ramificationProduct ρ B z)) = ramificationPotential ρ B z :=
  log_normSq_ramificationProduct ρ B fun h ↦
    not_exists.mpr hz ((ramificationProduct_eq_zero_iff ρ B z).mp h)

example :
    (∀ᵐ z, ramificationProduct ρ B z ≠ 0) ∧
    (fun z ↦ Real.log (normSq (ramificationProduct ρ B z))) =ᵐ[volume] ramificationPotential ρ B ∧
    LocallyIntegrable (fun z ↦ Real.log (normSq (ramificationProduct ρ B z))) :=
  ⟨ae_ramificationProduct_ne_zero ρ B, log_normSq_ramificationProduct_ae ρ B,
    locallyIntegrable_log_normSq_ramificationProduct ρ B⟩

end

example {H : Type*} [CommGroup H] [Finite H] (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
    (B : ∀ D : ↥((ContRepresentation.toRepresentation ℂ H
      (Fin (m + 1) → ℂ) ρ).reflectingHyperplanes), ReflectionCoordinates ρ D.val)
    (g : H) (z : V) :
    normSq (ramificationProduct ρ B (ρ g z)) = normSq (ramificationProduct ρ B z) :=
  normSq_ramificationProduct_action ρ B g z

-- Test the smooth Ricci identity plus all ramification terms on a single
-- uniformizing chart. There is no restriction on the isotropy at the support.
example {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)
    {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ))) (v r : V) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    Integrable (fun z ↦ (-Real.log (C.reducedMatrix z).det.re +
      Real.log (normSq (ramificationProduct C.ρ B z))) *
      localDDC φ z ![v,r]) ∧
    (∫ z, (-Real.log (C.reducedMatrix z).det.re +
      Real.log (normSq (ramificationProduct C.ρ B z))) *
      localDDC φ z ![v,r]) =
      (∫ z, φ z * (a • C.reducedForm t z -
        (a * t) • ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) +
          localDDC (C.ricciCorrection f) z) ![v,r]) +
        2 * Real.pi * ramificationIntegral C.ρ B φ v r := by
  let := C.finite
  intro B
  obtain ⟨hi, -, he⟩ :=
    C.integral_neg_log_det_reducedMatrix_mul_localDDC hs hhol hf hm hφ hc hφU v r
  have hj := integrable_log_normSq_ramificationProduct_mul_localDDC C.ρ B hφ hc v r
  simp only [add_mul]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, he,
    integral_log_normSq_ramificationProduct_mul_localDDC C.ρ B hφ hc]

assert_no_sorry LeanGeometry.Kahler.ramificationProduct
assert_no_sorry LeanGeometry.Kahler.analyticAt_ramificationProduct
assert_no_sorry LeanGeometry.Kahler.ramificationProduct_eq_zero_iff
assert_no_sorry LeanGeometry.Kahler.ae_ramificationProduct_ne_zero
assert_no_sorry LeanGeometry.Kahler.log_normSq_ramificationProduct
assert_no_sorry LeanGeometry.Kahler.log_normSq_ramificationProduct_ae
assert_no_sorry LeanGeometry.Kahler.locallyIntegrable_log_normSq_ramificationProduct
assert_no_sorry LeanGeometry.Kahler.integrable_log_normSq_ramificationProduct_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.integral_log_normSq_ramificationProduct_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.normSq_ramificationProduct_action
