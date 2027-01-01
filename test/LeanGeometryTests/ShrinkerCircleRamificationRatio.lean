module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationRatio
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

-- The three charts need not have the same stabilizer.
example {x'' : hw.circleLevel u hgen t}
    (F : hw.CircleQuotientChart u hgen t x'') {q : Q}
    (hc : q ∈ C.V) (hd : q ∈ D.V) (hf : q ∈ F.V) :
    0 < C.ramificationRatio F q ∧
      F.ramificationDensity q = C.ramificationRatio F q * C.ramificationDensity q ∧
      D.ramificationRatio F q * C.ramificationRatio D q = C.ramificationRatio F q :=
  ⟨((C.ramificationRatio_spec F hh hp).2 q ⟨hc, hf⟩).1,
    ((C.ramificationRatio_spec F hh hp).2 q ⟨hc, hf⟩).2,
    C.ramificationRatio_cocycle D hh hp F ⟨⟨hc, hd⟩, hf⟩⟩

example {z : E} (hz : z ∈ C.U) (hd : C.proj z ∈ D.V) :
    ∃ k : E → ℂ, AnalyticAt ℂ k z ∧ k z ≠ 0 ∧
      ∀ᶠ a in 𝓝 z, C.ramificationRatio D (C.proj a) = Complex.normSq (k a) :=
  C.exists_ramificationRatio_proj D hh hp hz hd

-- The support need not lie in one neighborhood of a chosen transition.
example {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hm : MapsTo C.proj (tsupport φ) D.V) (v r : E) :
    Integrable (fun a ↦ Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) ∧
    Integrable (fun a ↦ Real.log (D.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) ∧
    (∫ a, Real.log (D.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) =
      ∫ a, Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r] :=
  C.integral_log_ramificationDensity_eq_on_overlap D hh hp hφ hc hs hm v r

assert_no_sorry subset_closure_ramificationDensity_ne_zero
assert_no_sorry eqOn_of_mul_ramificationDensity_eq
assert_no_sorry ramificationRatio
assert_no_sorry exists_ramificationRatio_proj
assert_no_sorry ramificationRatio_spec
assert_no_sorry ramificationRatio_cocycle
assert_no_sorry integral_log_ramificationDensity_eq_on_overlap

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
