module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciTestForm
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MeasureTheory
open scoped Manifold ContDiff ComplexOrder Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

-- On complementary tests, substitute the decomposition into the overlap identity.
example (η : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) (v : Fin (m + m + 2) → E) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    let T := fun z ↦ testDDC (C.liftedOverlap D) (m + m) η z v
    (∫ z, Real.log (D.ramificationDensity (C.proj z)) • T z) =
      ∫ z, (-Real.log (C.reducedMatrix z).det.re) • T z +
        Real.log (Complex.normSq (ramificationProduct C.ρ B z)) • T z := by
  let := C.finite
  intro B T
  exact (C.integral_log_ramificationDensity_smul_testDDC_eq D hh hp η v).2.2.trans
    (integral_congr_ae (C.log_ramificationDensity_smul_testDDC_ae_eq D hh hp η v))

assert_no_sorry log_ramificationDensity_smul_testDDC_ae_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MeasureTheory
open scoped Manifold ContDiff ComplexOrder Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)

variable
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

example [T3Space X]
    {f : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)
    (η : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
    let L := fun z ↦ Real.log (D.ramificationDensity (C.proj z)) •
      testDDC (C.liftedOverlap D) (m + m) η z v
    let W := fun z ↦ a • C.reducedForm t z -
      (a * t) • ((2 : ℝ) • localDDC (fun b : E ↦ C.y (t,b)) z) +
        localDDC (C.ricciCorrection f) z
    let M := fun z ↦ pairedWedge μ (μ).continuous₂ (W z) (η z)
      (v ∘ Fin.cast (Nat.add_comm 2 (m + m)))
    let R := fun d (p : Fin m → ℂ) ↦ η ((B d).tangentEquiv.symm p : E)
      (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E))
    Integrable L ∧ Integrable M ∧ (∀ d, Integrable (R d)) ∧
      (∫ z, L z) = (∫ z, M z) + (2 * Real.pi) •
        ∑ d, ((Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ) - 1) • ∫ p, R d p :=
  C.integral_log_ramificationDensity_smul_testDDC D hh hp hs hf hm η

assert_no_sorry integral_log_ramificationDensity_smul_testDDC

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
