module

import LeanGeometry.Bridges.Kahler.ShrinkerTorusMoment
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff Topology

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "L" => (Fin k → ℝ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

example (hw : IsPositiveForm w) (u v : FunR) (q : Chart n X) (z : V) :
    hw.chartGradient (u + v) q z = hw.chartGradient u q z + hw.chartGradient v q z :=
  hw.chartGradient_add u v q z

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_add

example (hw : IsPositiveForm w) (c : ℝ) (u : FunR) (q : Chart n X) (z : V) :
    hw.chartGradient (c • u) q z = c • hw.chartGradient u q z :=
  hw.chartGradient_smul c u q z

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_smul

example (hw : IsPositiveForm w) (f : FunR) (a : ℝ) (u v : FunR) (x : X) :
    hw.momentOperator f a (u + v) x = hw.momentOperator f a u x + hw.momentOperator f a v x :=
  hw.momentOperator_add f a u v x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.momentOperator_add

example (hw : IsPositiveForm w) (f : FunR) (a c : ℝ) (u : FunR) (x : X) :
    hw.momentOperator f a (c • u) x = c * hw.momentOperator f a u x :=
  hw.momentOperator_smul f a c u x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.momentOperator_smul

variable [T3Space X] {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X]
    [ContinuousSMul G X]

example (hs : IsKahlerRicciShrinker w f a)
    (e : G ≃ₜ* (Fin k → Circle)) (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (hf : ∀ (g : G) (x : X), f (g • x) = f x)
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u,v])
    (ξ : L) :
    ∃! u : FunR, (∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z ξ = Complex.I • hs.positive.chartGradient u q z) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 :=
  hs.existsUnique_torus_moment e hh hf hp ξ

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.existsUnique_torus_moment

example (hs : IsKahlerRicciShrinker w f a)
    (e : G ≃ₜ* (Fin k → Circle)) (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (hf : ∀ (g : G) (x : X), f (g • x) = f x)
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u,v]) :
    ∃ μ : X → L →L[ℝ] ℝ, ContMDiff J 𝓘(ℝ, L →L[ℝ] ℝ) ∞ μ ∧
      ∀ ξ : L, ∃ u : FunR, (∀ x, μ x ξ = u x) ∧
        (∀ (q : Chart n X) z, z ∈ q.val.target →
          torusGenerator e q z ξ = Complex.I • hs.positive.chartGradient u q z) ∧
        ∀ x, hs.positive.momentOperator f a u x = 0 :=
  hs.exists_torus_momentMap e hh hf hp

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_torus_momentMap
