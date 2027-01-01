module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTestForm
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter MulAction Set MeasureTheory
open scoped Manifold ContDiff Topology ComplexOrder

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

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

open scoped Distributions

-- Test any form of complementary bidegree in complex dimension m + 1.
example (η : {η : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ) //
      ∀ z, (η z).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) m m})
    (v : Fin (m + m + 2) → E) :
    let T := fun z ↦ testDDC (C.liftedOverlap D) (m + m) η.val z v
    Integrable (fun z ↦ Real.log (C.ramificationDensity (C.proj z)) • T z) ∧
    Integrable (fun z ↦ Real.log (D.ramificationDensity (C.proj z)) • T z) ∧
    (∫ z, Real.log (D.ramificationDensity (C.proj z)) • T z) =
      ∫ z, Real.log (C.ramificationDensity (C.proj z)) • T z :=
  C.integral_log_ramificationDensity_smul_testDDC_eq D hh hp η.val v

assert_no_sorry liftedOverlap
assert_no_sorry integral_log_ramificationDensity_smul_testDDC_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
