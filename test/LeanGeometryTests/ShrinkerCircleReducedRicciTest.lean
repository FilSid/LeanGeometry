module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedRicciTest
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

open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

-- Use the same formula with the first density on the common overlap.
example
    (η : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
    let L := fun z ↦ Real.log (C.ramificationDensity (C.proj z)) •
      testDDC (C.liftedOverlap D) (m + m) η z v
    let M := fun z ↦ pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (η z)
      (v ∘ Fin.cast (Nat.add_comm 2 (m + m)))
    let R := fun d (p : Fin m → ℂ) ↦ η ((B d).tangentEquiv.symm p : E)
      (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E))
    Integrable L ∧ Integrable M ∧ (∀ d, Integrable (R d)) ∧
      (∫ z, L z) = (∫ z, M z) + (2 * Real.pi) •
        ∑ d, ((Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ) - 1) • ∫ p, R d p := by
  let := C.finite
  intro B v L M R
  obtain ⟨hl, -, he⟩ := C.integral_log_ramificationDensity_smul_testDDC_eq D hh hp η v
  obtain ⟨-, hm, hr, hh'⟩ :=
    C.integral_log_ramificationDensity_smul_testDDC_reducedRicci D hh hp η
  exact ⟨hl, hm, hr, he.symm.trans hh'⟩

assert_no_sorry integral_neg_log_det_reducedMatrix_smul_testDDC
assert_no_sorry integral_log_ramificationDensity_smul_testDDC_reducedRicci

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
