module

import LeanGeometry.Bridges.Kahler.PoincareLelongRamification
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeakRicci
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler MeasureTheory KAWA Complex
open scoped ContDiff Manifold

variable {m : ℕ}
local notation "V" => (Fin (m + 1) → ℂ)

section

variable {H : Type*} [Group H] [Finite H] (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
    (B B' : ∀ D : ↥((ContRepresentation.toRepresentation ℂ H
      (Fin (m + 1) → ℂ) ρ).reflectingHyperplanes), ReflectionCoordinates ρ D.val)
    {φ : (Fin (m + 1) → ℂ) → ℝ}
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V ρ)

example (hρ : Function.Injective ρ) :
    Nonempty (∀ D : ↥((σ).reflectingHyperplanes), ReflectionCoordinates ρ D.val) :=
  ⟨ramificationCoordinates ρ hρ⟩

example : LocallyIntegrable (fun z : V ↦ ∑ D : ↥((σ).reflectingHyperplanes),
    ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) * Real.log (normSq ((B D).e z).1)) :=
  locallyIntegrable_ramificationPotential ρ B

variable (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : Fin (m + 1) → ℂ)
include hφ hc

example : Integrable (fun z ↦ ramificationPotential ρ B z * localDDC φ z ![u,v]) :=
  integrable_ramificationPotential_mul_localDDC ρ B hφ hc u v

example :
    (∫ z, ramificationPotential ρ B z * localDDC φ z ![u,v]) =
      2 * Real.pi * ∑ D : ↥((σ).reflectingHyperplanes),
        ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) * (B D).hyperplaneIntegral φ u v :=
  integral_ramificationPotential_mul_localDDC ρ B hφ hc u v

example (D : ↥((σ).reflectingHyperplanes)) :
    (B D).hyperplaneIntegral φ u v = (B' D).hyperplaneIntegral φ u v :=
  (B D).hyperplaneIntegral_congr (B' D) hφ hc u v

example : ramificationIntegral ρ B φ u v = ramificationIntegral ρ B' φ u v :=
  ramificationIntegral_congr ρ B B' hφ hc u v

example :
    (∫ z, ramificationPotential ρ B z * localDDC φ z ![u,v]) =
      ∫ z, ramificationPotential ρ B' z * localDDC φ z ![u,v] :=
  integral_ramificationPotential_mul_localDDC_congr ρ B B' hφ hc u v

end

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
    Integrable (fun z ↦ (-Real.log (C.reducedMatrix z).det.re + ramificationPotential C.ρ B z) *
      localDDC φ z ![v,r]) ∧
    (∫ z, (-Real.log (C.reducedMatrix z).det.re + ramificationPotential C.ρ B z) *
      localDDC φ z ![v,r]) =
      (∫ z, φ z * (a • C.reducedForm t z -
        (a * t) • ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) +
          localDDC (C.ricciCorrection f) z) ![v,r]) +
        2 * Real.pi * ramificationIntegral C.ρ B φ v r := by
  let := C.finite
  intro B
  obtain ⟨hi, -, he⟩ :=
    C.integral_neg_log_det_reducedMatrix_mul_localDDC hs hhol hf hm hφ hc hφU v r
  have hj := integrable_ramificationPotential_mul_localDDC C.ρ B hφ hc v r
  simp only [add_mul]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, he, integral_ramificationPotential_mul_localDDC C.ρ B hφ hc]

assert_no_sorry LeanGeometry.ReflectionCoordinates.hyperplaneIntegral_congr
assert_no_sorry LeanGeometry.Kahler.ramificationCoordinates
assert_no_sorry LeanGeometry.Kahler.ramificationPotential
assert_no_sorry LeanGeometry.Kahler.ramificationIntegral
assert_no_sorry LeanGeometry.Kahler.locallyIntegrable_ramificationPotential
assert_no_sorry LeanGeometry.Kahler.integrable_ramificationPotential_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.integral_ramificationPotential_mul_localDDC
assert_no_sorry LeanGeometry.Kahler.ramificationIntegral_congr
assert_no_sorry LeanGeometry.Kahler.integral_ramificationPotential_mul_localDDC_congr
