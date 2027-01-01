module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationOverlap
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler MeasureTheory KAWA Complex
open scoped ContDiff Manifold

variable {m : ℕ}
local notation "V" => (Fin (m + 1) → ℂ)

-- The second chart supplies the density. The smooth term and the full
-- ramification integral are computed on the first uniformizing chart.
example {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x y : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    (D : hw.CircleQuotientChart u hgen t y)
    [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun b : X ↦ g • b))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)
    {z : V} (hz : z ∈ C.U) (hd : C.proj z ∈ D.V) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∧
      Set.MapsTo C.proj W D.V ∧
      ∀ φ : V → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∀ v r : V,
        Integrable (fun b ↦ Real.log (D.ramificationDensity (C.proj b)) * localDDC φ b ![v,r]) ∧
        (∫ b, Real.log (D.ramificationDensity (C.proj b)) * localDDC φ b ![v,r]) =
          (∫ b, φ b * (a • C.reducedForm t b -
            (a * t) • ((2 : ℝ) • localDDC (fun p : V ↦ C.y (t,p)) b) +
              localDDC (C.ricciCorrection f) b) ![v,r]) +
            2 * Real.pi * ramificationIntegral C.ρ B φ v r := by
  let := C.finite
  intro B
  obtain ⟨W, ho, hw', hu, hmap, hpair⟩ :=
    C.exists_integral_log_ramificationDensity_eq D hhol hp hz hd
  refine ⟨W, ho, hw', hu, hmap, ?_⟩
  intro φ hφ hc hW v r
  have hφU := hW.trans hu
  obtain ⟨-, hg, hgf⟩ := hpair φ hφ hc hW v r
  refine ⟨hg, hgf.trans ?_⟩
  rw [(C.integral_log_ramificationDensity_proj_mul_localDDC hhol hp hφ hc hφU v r).2]
  obtain ⟨hi, -, he⟩ :=
    C.integral_neg_log_det_reducedMatrix_mul_localDDC hs hhol hf hm hφ hc hφU v r
  have hj := integrable_log_normSq_ramificationProduct_mul_localDDC C.ρ B hφ hc v r
  simp only [add_mul]
  rw [integral_add hi hj, he,
    integral_log_normSq_ramificationProduct_mul_localDDC C.ρ B hφ hc]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_ramificationDensity_transition
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_integral_log_ramificationDensity_eq
