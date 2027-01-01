module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleReductionPairing
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciRestriction
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciCorrection
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Filter Set
open scoped Manifold ContDiff Distributions
open ContinuousAlternatingMap (pairedWedge)

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

assert_no_sorry reductionPairing
assert_no_sorry integrable_and_reductionPairing_eq_smoothRicciPairing

example [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin (m + 2) → ℂ) 𝓘(ℝ) u t) :
    ∃ D : hw.CircleQuotientChart u hgen t x,
      (D.U : Set (Fin (m + 2 - 1) → ℂ)) ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∧
      D.reducedForm = C.reducedForm ∧
      ∀ θ : 𝓓(D.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
        D.reductionPairing a (hw.circleRicciCorrection u hgen f hhol hf hp t hreg) θ =
          D.smoothRicciPairing θ := by
  obtain ⟨D, hd, -, -, -, hF, -, -, he⟩ :=
    C.exists_reducedRicci_restriction hs hhol hf hm univ_mem
  refine ⟨D, hd.trans inter_subset_left, hF, fun θ ↦ ?_⟩
  have hψ : hw.circleRicciCorrection u hgen f hhol hf hp t hreg ∘ D.proj = D.ricciCorrection f :=
    funext (D.circleRicciCorrection_proj f hhol hf hp hreg)
  refine (D.integrable_and_reductionPairing_eq_smoothRicciPairing a
    (hw.circleRicciCorrection u hgen f hhol hf hp t hreg) θ ?_).2
  intro z hz
  rw [hψ]
  exact (he z hz).2

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
