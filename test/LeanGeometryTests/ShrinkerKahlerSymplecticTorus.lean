module

import LeanGeometry.Bridges.Kahler.KahlerSymplecticTorus
import LeanGeometry.Bridges.Kahler.ShrinkerKillingClosure
import LeanGeometry.Bridges.Kahler.ShrinkerCompactAbelianTorus
import Mathlib.Util.AssertNoSorry

/-! Darboux charts for the actual compact closure of the rotated gradient flow. -/

open LeanGeometry LeanGeometry.Kahler KAWA TauCeti Set
open scoped ContDiff Manifold

attribute [local instance] KAWA.real_smooth_manifold

example {k : ℕ} {G : Type*} [TopologicalSpace G] [Group G] (e : G ≃ₜ* (Fin k → Circle))
    (H : Subgroup G) [CompactSpace H] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E H), LieGroup 𝓘(ℝ, E) ∞ H :=
  exists_lieGroup_subgroup_pi_circle e H

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℝ, V)

-- Use a single torus for the Hamiltonian trajectory and all the isotropy charts.
example (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)) (k : ℕ)
        (_ : isometricFlowClosure Φ hi ≃ₜ* (Fin k → Circle)),
      (∀ t x (v : TangentSpace J (Φ t x)),
        (kahlerTwoForm w).eval₂ (Φ t x) (mfderiv 𝓘(ℝ) J (fun s ↦ Φ s x) t (1 : ℝ)) v =
          -mvfderiv J f (Φ t x) v) ∧
      ∀ (H : Subgroup (isometricFlowClosure Φ hi)) [CompactSpace H] (p : X),
        (∀ g : H, g • p = p) →
          ∃ c : PartialDiffeomorph J J X V ∞, p ∈ c.source ∧ c p = 0 ∧
            (∀ g : H, ∀ x ∈ c.source,
              g • x ∈ c.source ∧ c (g • x) = mfderiv J J (g • ·) p (c x)) ∧
            (∀ x ∈ c.source, ∀ u v : TangentSpace J x,
              (kahlerTwoForm w).eval₂ x u v =
                (kahlerTwoForm w).eval₂ p (mvfderiv J c x u) (mvfderiv J c x v)) ∧
            ∀ x ∈ c.source,
              (∀ g : H, g • x = x) ↔ ∀ g : H, mfderiv J J (g • ·) p (c x) = c x := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, hsm, hγ, hh, hc, _⟩ := hs.exists_isometric_rotated_gradient_flow
  obtain ⟨k, ⟨e⟩⟩ :=
    isometricFlowClosure.exists_continuousMulEquiv_pi_circle (n := n) Φ hi hh hc
  refine ⟨Φ, hi, k, e, fun t x v ↦ (hγ x).kahlerTwoForm_mfderiv (mem_univ t) v, ?_⟩
  intro H _ p hfix
  exact hs.positive.exists_equivariant_darbouxChart_subgroup e H
    (isometricFlowClosure.contMDiff_smul (n := n) Φ hi hh)
    (fun g q _ hz ↦ hs.positive.pullbackPairing_eq_of_rotated_gradient_flow_closure
      f Φ hi hγ hsm hh g q hz) hfix

assert_no_sorry LeanGeometry.Kahler.exists_lieGroup_subgroup_pi_circle
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_equivariant_darbouxChart_subgroup
