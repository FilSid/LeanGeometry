module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTransition
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler Filter
open scoped Topology Manifold ContDiff

open KAWA MeasureTheory

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)

variable [T2Space X]
example
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])
    {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    letI := C.finite
    letI := D.finite
    let B := ramificationCoordinates C.ρ C.injective
    let B' := ramificationCoordinates D.ρ D.injective
    ∃ (A : E → E) (k : E → ℂ) (W : Set E), A z = v ∧
      IsLocalDiffeomorphAt K K ω A z ∧ W ∈ 𝓝 z ∧
      (∀ a ∈ W, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
        Complex.normSq (ramificationProduct D.ρ B' (A a)) / (D.reducedMatrix (A a)).det.re =
          Complex.normSq (k a) *
            (Complex.normSq (ramificationProduct C.ρ B a) / (C.reducedMatrix a).det.re)) ∧
      ∀ᵐ a, a ∈ W →
        -Real.log (D.reducedMatrix (A a)).det.re +
            Real.log (Complex.normSq (ramificationProduct D.ρ B' (A a))) =
          -Real.log (C.reducedMatrix a).det.re +
            Real.log (Complex.normSq (ramificationProduct C.ρ B a)) +
            Real.log (Complex.normSq (k a)) := by
  let := C.finite
  let := D.finite
  intro B B'
  obtain ⟨A, h, ha, hA, hl⟩ := C.exists_ramification_transition D hh hp hz hv he
  obtain ⟨W, hW, hs⟩ := eventually_iff_exists_mem.mp hl
  refine ⟨A, fun a ↦ h a * (fderiv ℂ A a).toLinearMap.det, W, ha, hA, hW, ?_, ?_⟩
  · intro a ha'
    obtain ⟨hc, hd, hπ, -, -, -, -, hn, -⟩ := hs a ha'
    exact ⟨hc, hd, hπ, hn⟩
  · filter_upwards [ae_ramificationProduct_ne_zero C.ρ B] with a ha'
    intro hw'
    exact (hs a hw').2.2.2.2.2.2.2.2 ha'

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_ramification_transition
