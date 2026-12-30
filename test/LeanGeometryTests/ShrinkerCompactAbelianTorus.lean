module

import LeanGeometry.Bridges.Kahler.ShrinkerCompactAbelianTorus
import Mathlib.Util.AssertNoSorry

/-! Verify both the abstract criterion and its use on the shrinker's actual isometric flow. -/

open LeanGeometry LeanGeometry.Kahler KAWA Set
open scoped ContDiff Manifold Topology

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [ConnectedSpace G] [IsMulCommutative G]
    (hn : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) :
    ∃ m : ℕ, Nonempty (G ≃ₜ* (Fin m → Circle)) :=
  exists_continuousMulEquiv_pi_circle_of_no_small_subgroups hn

section Flow
variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)

example {T X : Type*} [TopologicalSpace T] [AddCommGroup T] [ConnectedSpace T]
    [EMetricSpace X] [ChartedSpace V X] [IsManifold I ω X] [ConnectedSpace X]
    (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t)) (hh : ∀ t, ContMDiff I I ω (Φ t))
    (hc : CompactSpace (isometricFlowClosure Φ hi)) :
    ∃ m : ℕ, Nonempty (isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) :=
  isometricFlowClosure.exists_continuousMulEquiv_pi_circle (n := n) Φ hi hh hc

end Flow

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T3Space X] [ConnectedSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n

example (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)),
      ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      CompactSpace (isometricFlowClosure Φ hi) ∧
      (∀ g : isometricFlowClosure Φ hi, ContMDiff I I ω (fun x : X ↦ g • x) ∧
        ∀ x : X, f (g • x) = f x) ∧
      ∃ (m : ℕ) (e : isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle))
        (ρ : Multiplicative ℝ →ₜ* (Fin m → Circle)),
        DenseRange ρ ∧ (∀ t, e.symm (ρ t) = isometricFlowClosure.time Φ hi t) ∧
        ∀ t x, e.symm (ρ t) • x = Φ t.toAdd x :=
  hs.exists_rotated_gradient_torus

-- Recover a faithful action by the product of circles itself, with the prescribed velocity.
example (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (m : ℕ) (ρ : Multiplicative ℝ →ₜ* (Fin m → Circle))
      (A : (Fin m → Circle) →ₜ* (X ≃ᵢ X)),
      DenseRange ρ ∧ Function.Injective A ∧
      (∀ z, ContMDiff I I ω (A z) ∧ ∀ x, f (A z x) = f x) ∧
      ∀ x, hs.positive.IsRotatedGradientCurveOn f
        (fun t ↦ A (ρ (Multiplicative.ofAdd t)) x) univ := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, _, hγ, _, ha, m, e, ρ, hd, _, hact⟩ := hs.exists_rotated_gradient_torus
  let A : (Fin m → Circle) →ₜ* (X ≃ᵢ X) :=
    ⟨(isometricFlowClosure Φ hi).subtype.comp e.symm.toMulEquiv.toMonoidHom,
      continuous_subtype_val.comp e.symm.continuous⟩
  refine ⟨m, ρ, A, hd, Subtype.val_injective.comp e.symm.injective, fun z ↦ ha (e.symm z), ?_⟩
  intro x
  have he : (fun t ↦ A (ρ (Multiplicative.ofAdd t)) x) = fun t ↦ Φ t x :=
    funext fun t ↦ hact (Multiplicative.ofAdd t) x
  rw [he]
  exact hγ x

assert_no_sorry LeanGeometry.exists_continuousMulEquiv_pi_circle_of_no_small_subgroups
assert_no_sorry LeanGeometry.isometricFlowClosure.exists_continuousMulEquiv_pi_circle
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_rotated_gradient_torus
