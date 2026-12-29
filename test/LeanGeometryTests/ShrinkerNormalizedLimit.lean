module

import LeanGeometry.Bridges.Kahler.ShrinkerNormalizedLimit
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Set
open Real (exp)
open scoped ContDiff Manifold Topology

attribute [local instance] realEuclideanModel_manifold

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {π : X → V(d)} (hd : d ≤ n) (hπ : IsProperMap π) (ho : Function.Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z)
    (hr : regularValues n d π id = univ) (hC : ∀ y, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    (hnorm : ∃ (e : Chart n X) (z : Fin n → ℂ), z ∈ e.val.target ∧ ∀ v,
      (∀ u, fderiv ℂ (π ∘ e.val.symm) z u = 0 → w.val e z ![u, Complex.I • v] = 0) →
      w.val e z ![v, Complex.I • v] = ∑ j, ‖fderiv ℂ (π ∘ e.val.symm) z v j‖ ^ 2)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d) :
    (∀ j, rate j = a) ∧ ∃ c : ℝ, TendstoLocallyUniformly
      (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + c))
      (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop :=
  hs.exists_radial_limit_of_normalized_submersion hR Φ hγ hd hπ ho hh hr hC rate hRate hnorm hlog

assert_no_sorry IsKahlerRicciShrinker.exists_radial_limit_of_normalized_submersion
