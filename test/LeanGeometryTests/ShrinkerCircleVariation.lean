module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleVariation
import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChart
import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle
import Mathlib.Util.AssertNoSorry

/-! Variation of a circle reduction at the regular levels of an actual shrinker. -/

open LeanGeometry.Kahler KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "M" => 𝓘(ℂ, W)
local notation "FunR" => C^∞⟮𝓘(ℝ, W), X; ℝ⟯
local notation "η" => (Pi.single 0 1 : W)

section Chart

variable [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

example (s : ℝ) (z : V) :
    let σ := circleReductionFamily C.y s
    let Ω := (w.val C.q (C.coordMap (σ z))).compContinuousLinearMap (fderiv ℝ C.coordMap (σ z))
    C.reducedForm s z = Ω.compContinuousLinearMap (fderiv ℝ σ z) := rfl

example (f : FunR) {a : ℝ}
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0) {p : W} (hp : p ∈ C.coordDomain) :
    fderiv ℝ (pullbackReductionPotential w f C.q C.coordMap) p η = 0 ∧
    fderiv ℝ (pullbackReductionPotential w f C.q C.coordMap) p (Complex.I • η) =
      -2 * a * u (C.q.val.symm (C.coordMap p)) :=
  C.fderiv_pullbackReductionPotential f hhol hf hm hp

example [T3Space X] {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0) :
    ∀ᶠ p in 𝓝 (t, (0 : V)), HasDerivAt (fun r ↦ C.reducedForm r p.2)
      ((2 : ℝ) • localDDC (fun b ↦ C.y (p.1,b)) p.2) p.1 :=
  C.eventually_hasDerivAt_reducedForm hs hhol hf hm

end Chart

-- A single effective circle works for every orbit on each sufficiently small
-- positive level. Neither the action nor a potential on its quotient is given.
example [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR)
        (hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
          HasDerivAt (fun s ↦ q.val (Circle.exp s • b))
            (Complex.I • hs.positive.chartGradient u q (q.val b)) 0),
      FaithfulSMul Circle X ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ, t ∈ range u ∧
        ∀ x : hs.positive.circleLevel u hgen t, ∃ C : hs.positive.CircleQuotientChart u hgen t x,
          ∀ᶠ p in 𝓝 (t, (0 : V)), HasDerivAt (fun r ↦ C.reducedForm r p.2)
            ((2 : ℝ) • localDDC (fun b ↦ C.y (p.1,b)) p.2) p.1 := by
  obtain ⟨act, hc, u, hgen, heff, hhol, hf, _, hm, _, _, _, _, hr, δ, hδ, hreg⟩ :=
    hs.exists_regular_hamiltonian_circle
  refine ⟨act, hc, u, hgen, heff, δ, hδ, fun t ht ↦ ⟨hr t ht.1, fun x ↦ ?_⟩⟩
  obtain ⟨C⟩ := hs.positive.nonempty_circleQuotientChart u hgen hhol t (hreg t ht).1 x
  exact ⟨C, C.eventually_hasDerivAt_reducedForm hs hhol hf hm⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.reducedForm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.fderiv_pullbackReductionPotential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.eventually_hasDerivAt_reducedForm
