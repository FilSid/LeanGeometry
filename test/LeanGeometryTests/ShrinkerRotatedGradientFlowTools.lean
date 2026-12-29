module

import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Geometry.Kahler.GradientHolomorphic
import LeanGeometry.Geometry.Kahler.GradientVariation
import Mathlib.Util.AssertNoSorry

/-! Exact types for the general flow and variation lemmas used by rotated gradients. -/

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

section RealFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

example (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : M ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hcomp : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v) :
    ∃ Φ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry Φ) ∧
      ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) v :=
  exists_contMDiff_flow_of_complete v hv hcomp

end RealFlow

section ChartFlow

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n

example (Φ : Flow ℝ X) (hsm : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (e q : Chart n X) (z : V) (t : ℝ) (hz : z ∈ e.val.target)
    (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun s ↦ q.val ∘ Φ s ∘ e.val.symm)) (t,z) :=
  contDiffAt_flow_in_charts hsm e q z t hz hq

variable (U : Chart n X → (Fin n → ℂ) → (Fin n → ℂ)) (Φ : ℝ → X → X)
    (h₀ : ∀ x, Φ 0 x = x) (hΦ : ∀ t, Continuous (Φ t))
    (hγ : ∀ x t, ContinuousAt (fun s ↦ Φ s x) t ∧ ∀ e : Chart n X, Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (U e (e.val (Φ t x))) t)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (U e) z)
    (hd : ∀ (e q : Chart n X) z t, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℝ 2 (Function.uncurry (fun s ↦ q.val ∘ Φ s ∘ e.val.symm)) (t, z))

include U h₀ hΦ hγ ha hd

example (e q : Chart n X) {z : V} (t : ℝ)
    (hz : z ∈ e.val.target) (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z :=
  differentiableAt_flow_of_chart_velocity U Φ h₀ hΦ hγ ha hd e q t hz hq

example (e q : Chart n X) {z : V} (t : ℝ)
    (hz : z ∈ e.val.target) (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℂ ω (q.val ∘ Φ t ∘ e.val.symm) z :=
  contDiffAt_flow_of_chart_velocity U Φ h₀ hΦ hγ ha hd e q t hz hq

example (t : ℝ) : ContMDiff I I ω (Φ t) :=
  contMDiff_flow_of_chart_velocity U Φ h₀ hΦ hγ ha hd t

end ChartFlow

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E [⋀^Fin 2]→L[ℝ] ℝ} {B : E [⋀^Fin 2]→L[ℝ] ℝ}
    {U V : ℝ → E} {u v : E} {t : ℝ}
    (hA : HasDerivAt A B t) (hU : HasDerivAt U u t) (hV : HasDerivAt V v t) :
    HasDerivAt (fun s ↦ A s ![U s, V s])
      (B ![U t, V t] + A t ![u, V t] + A t ![U t, v]) t :=
  hasDerivAt_two_form hA hU hV

assert_no_sorry LeanGeometry.Kahler.exists_contMDiff_flow_of_complete
assert_no_sorry LeanGeometry.Kahler.contDiffAt_flow_in_charts
assert_no_sorry LeanGeometry.Kahler.differentiableAt_flow_of_chart_velocity
assert_no_sorry LeanGeometry.Kahler.contDiffAt_flow_of_chart_velocity
assert_no_sorry LeanGeometry.Kahler.contMDiff_flow_of_chart_velocity
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_two_form
