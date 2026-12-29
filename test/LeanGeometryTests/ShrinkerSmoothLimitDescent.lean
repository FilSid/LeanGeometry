module

import LeanGeometry.Bridges.Kahler.SmoothLimitDescent
import Mathlib.Util.AssertNoSorry

open Filter Function KAWA LeanGeometry.Kahler Set
open scoped ContDiff Manifold

local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {Z : X → V(d)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z : X → B}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z) :
    ContMDiff I(n) 𝓘(ℂ, B) ω Z :=
  contMDiff_of_contDiffAt_comp_chart_symm hh

assert_no_sorry contMDiff_of_contDiffAt_comp_chart_symm

example (hhol : ContMDiff I(n) I(d) ω Z)
    (hsub : ∀ x, Surjective (mfderiv I(n) I(d) Z x)) (ho : Surjective Z)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : X → F} {H : V(d) → F}
    (hp : ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, F) ∞ p) (hH : ∀ x, p x = H (Z x)) :
    ContDiff ℝ ∞ H :=
  contDiff_of_holomorphic_submersion_factor hhol hsub ho hp hH

example [T3Space X] [PreconnectedSpace X] {w : ↥(closedForms n X)} {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hZ : IsProperMap Z) (ho : Surjective Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hC : ∀ y, IsPreconnected (Z ⁻¹' {y}))
    {p G : FunR} {b : ℝ} (hp : ∀ x, p x = G x / a)
    (hlim : TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop) :
    ∃ H : V(d) → ℝ, ContDiff ℝ ∞ H ∧ ∀ x, p x = H (Z x) :=
  hs.exists_smooth_descended_limit hR Φ hγ hZ ho hh hsub hC hp hlim

assert_no_sorry LeanGeometry.Kahler.contDiff_of_holomorphic_submersion_factor
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_smooth_descended_limit
