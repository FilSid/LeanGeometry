module

import LeanGeometry.Bridges.Kahler.ShrinkerFlowJacobian
import Mathlib.Util.AssertNoSorry

open KAWA Complex Filter LeanGeometry LeanGeometry.Kahler
open scoped ContDiff Topology Manifold

section
variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
variable {G η : (Fin n → ℂ) → Fin n → ℂ} {z v : Fin n → ℂ}

example (hG : ContDiffAt ℂ ω G z)
    (hi : (fderiv ℂ G z).IsInvertible) (hη : DifferentiableAt ℂ η (G z))
    (he : ∀ᶠ p in 𝓝 z, fderiv ℂ G p v = η (G p)) :
    let D := LinearMap.toMatrix' (fderiv ℂ η (G z)).toLinearMap
    fderiv ℝ (logJacobianNormSq G) z v = 2 * D.trace.re ∧
    fderiv ℝ (logJacobianNormSq G) z (I • v) = 2 * (I • D).trace.re :=
  fderiv_logJacobianNormSq_of_flowBox hG hi hη he

end

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f u : FunR)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun x : X ↦ g • x))
    (hf : ∀ (g : Circle) (x : X), f (g • x) = f x)
    (hgen : ∀ (x : X) (q : Chart n X), x ∈ q.val.source →
      HasDerivAt (fun t ↦ q.val (Circle.exp t • x)) (I • hw.chartGradient u q (q.val x)) 0)
    (e : Chart n X) (G : V → V) {z v : V} {a : ℝ} (hz : G z ∈ e.val.target)
    (hG : ContDiffAt ℂ ω G z) (hi : (fderiv ℂ G z).IsInvertible)
    (he : ∀ᶠ p in 𝓝 z, fderiv ℂ G p v = I • hw.chartGradient u e (G p))
    (hm : hw.momentOperator f a u (e.val.symm (G z)) = 0) :
    fderiv ℝ (pullbackReductionPotential w f e G) z v = 0 ∧
    fderiv ℝ (pullbackReductionPotential w f e G) z (I • v) = -2 * a * u (e.val.symm (G z)) :=
  hw.fderiv_pullbackReductionPotential f u hhol hf hgen e G hz hG hi he hm

-- On the level u = s these are the two derivatives needed for the
-- pullback by the section of the level.
example (hw : IsPositiveForm w) (f u : FunR)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun x : X ↦ g • x))
    (hf : ∀ (g : Circle) (x : X), f (g • x) = f x)
    (hgen : ∀ (x : X) (q : Chart n X), x ∈ q.val.source →
      HasDerivAt (fun t ↦ q.val (Circle.exp t • x)) (I • hw.chartGradient u q (q.val x)) 0)
    (e : Chart n X) (G : V → V) (z v : V) (a s : ℝ) (hz : G z ∈ e.val.target)
    (hG : ContDiffAt ℂ ω G z) (hi : (fderiv ℂ G z).IsInvertible)
    (he : ∀ᶠ p in 𝓝 z, fderiv ℂ G p v = I • hw.chartGradient u e (G p))
    (hn : ∀ x, hw.momentOperator f a u x = 0) (hs : u (e.val.symm (G z)) = s) :
    let P := f ∘ e.val.symm ∘ G - fun p ↦ Real.log (holomorphicPullbackMatrix w e G p).det.re
    fderiv ℝ P z v = 0 ∧ fderiv ℝ P z (I • v) = -(2 * a * s) := by
  intro P
  have hP : P =ᶠ[𝓝 z] pullbackReductionPotential w f e G := by
    have ho := hG.continuousAt.eventually (e.val.open_target.eventually_mem hz)
    have hd := (hG.fderiv_right (m := 1) (by simp)).continuousAt
    filter_upwards [ho, hd.eventually hi.eventually_nhds]
      with p hp hpi
    exact (hw.pullbackReductionPotential_apply f e G hp hpi).symm
  rw [hP.fderiv_eq]
  simpa only [hs, neg_mul] using hw.fderiv_pullbackReductionPotential f u hhol hf hgen
    e G hz hG hi he (hn _)

assert_no_sorry LeanGeometry.Kahler.fderiv_logJacobianNormSq_of_flowBox
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_pullbackReductionPotential
