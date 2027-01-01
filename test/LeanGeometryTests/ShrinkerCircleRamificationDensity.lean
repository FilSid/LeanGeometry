module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationDensity
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter MulAction
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "U₀" => (C.U : Set (Fin (m + 2 - 1) → ℂ))
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

example {z : E} (hz : z ∈ C.U) :
    letI := C.finite
    let d : Q → ℝ := C.ramificationDensity
    ContinuousOn d C.V ∧ d (C.proj z) =
      Complex.normSq (ramificationProduct C.ρ (ramificationCoordinates C.ρ C.injective) z) /
        (C.reducedMatrix z).det.re :=
  ⟨C.continuousOn_ramificationDensity hh hp, C.ramificationDensity_proj hh hp hz⟩

local notation "R" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) E C.ρ)

example {z : E} (hz : z ∈ C.U) :
    letI := C.finite
    C.ramificationDensity (C.proj z) = 0 ↔
      z ∈ ⋃ D : (R).reflectingHyperplanes, (D.val : Set E) := by
  let := C.finite
  rw [Set.mem_iUnion]
  exact C.ramificationDensity_proj_eq_zero_iff hh hp hz

example :
    (C.U : Set (Fin (m + 2 - 1) → ℂ)) ⊆
      closure {a : E | C.ramificationDensity (C.proj a) ≠ 0} :=
  C.subset_closure_ramificationDensity_proj_ne_zero hh hp

open MeasureTheory

example {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U₀) (v r : E) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    Integrable (fun a ↦ Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) ∧
    (∫ a, Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) =
      ∫ a, (-Real.log (C.reducedMatrix a).det.re +
        Real.log (Complex.normSq (ramificationProduct C.ρ B a))) * localDDC φ a ![v,r] :=
  C.integral_log_ramificationDensity_proj_mul_localDDC hh hp hφ hc hs v r

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.ramificationDensity
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.ramificationDensity_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.continuousOn_ramificationDensity
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.ramificationDensity_proj_eq_zero_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.subset_closure_ramificationDensity_proj_ne_zero
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.integral_log_ramificationDensity_proj_mul_localDDC
