module

import LeanGeometry.Bridges.Kahler.ShrinkerTorusDirection
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry LeanGeometry.Kahler Multiplicative
open scoped Topology Manifold ContDiff

variable {k : ℕ}

example (ρ : Multiplicative ℝ →ₜ* (Fin k → Circle)) :
    ∃! ξ : Fin k → ℝ, ρ = torusOneParameter ξ :=
  existsUnique_torusOneParameter ρ

example (ρ : Multiplicative ℝ →ₜ* (Fin k → Circle)) :
    ∃ ξ : Fin k → ℝ, ∀ (t : ℝ) i, ρ (ofAdd t) i = Circle.exp (t * ξ i) := by
  obtain ⟨ξ, rfl, -⟩ := existsUnique_torusOneParameter ρ
  exact ⟨ξ, fun t i ↦ torusOneParameter_apply ξ (ofAdd t) i⟩

example (v : Fin k → ℤ) (hv : Finset.univ.gcd v = 1) :
    Function.Injective (fun z : Circle ↦ fun i ↦ z ^ v i) :=
  injective_circleDirection hv

example (v : Fin k → ℤ) (c t : ℝ) (i : Fin k) :
    torusOneParameter (c • fun j ↦ (v j : ℝ)) (ofAdd t) i = Circle.exp (t * c) ^ v i := by
  rw [torusOneParameter_smul_intCast, circleDirection_apply]

example [NeZero k] (ξ : Fin k → ℝ) {U : Set (Fin k → ℝ)} (hU : U ∈ 𝓝 ξ) :
    ∃ (c : ℝ) (v : Fin k → ℤ), 0 < c ∧ Finset.univ.gcd v = 1 ∧
      (c • fun i ↦ (v i : ℝ)) ∈ U ∧ Function.Injective (circleDirection v) :=
  exists_primitive_direction_mem ξ hU

-- Include both the one-dimensional case and the zero generator.
example {U : Set (Fin 1 → ℝ)} (hU : U ∈ 𝓝 0) :
    ∃ (c : ℝ) (v : Fin 1 → ℤ), 0 < c ∧ (c • fun i ↦ (v i : ℝ)) ∈ U ∧
      Function.Injective (circleDirection v) := by
  obtain ⟨c, v, hc, -, hv, hi⟩ := exists_primitive_direction_mem 0 hU
  exact ⟨c, v, hc, hv, hi⟩

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    [NoncompactSpace X]

example (hs : IsKahlerRicciShrinker w f a) (Φ : Flow ℝ X)
    (hγ : ∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) Set.univ) :
    ¬ ∀ t x, Φ t x = x :=
  hs.not_forall_rotated_gradient_eq_self Φ hγ

example (hs : IsKahlerRicciShrinker w f a) (Φ : Flow ℝ X)
    (hγ : ∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) Set.univ) :
    letI := hs.positive.toEMetricSpace
    ∀ (hi : ∀ t, Isometry (Φ t)) {m : ℕ},
      (isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) → 0 < m :=
  hs.rotated_gradient_torus_dim_pos Φ hγ

-- The same time parameter recovers the original flow. The perturbed circle
-- acts faithfully on the shrinker itself and preserves the given potential.
example (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)) (m : ℕ)
      (e : isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) (ξ : Fin m → ℝ),
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) Set.univ) ∧
      0 < m ∧ DenseRange (torusOneParameter ξ) ∧
      (∀ t x, e.symm (torusOneParameter ξ (ofAdd t)) • x = Φ t x) ∧
      ∀ U ∈ 𝓝 ξ, ∃ (c : ℝ) (v : Fin m → ℤ) (γ : Circle →ₜ* isometricFlowClosure Φ hi),
        0 < c ∧ Finset.univ.gcd v = 1 ∧ (c • fun i ↦ (v i : ℝ)) ∈ U ∧
        (∀ z, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ γ z • x)) ∧
        (∀ z x, f (γ z • x) = f x) ∧ (∀ z z', (∀ x : X, γ z • x = γ z' • x) → z = z') ∧
        (∀ z i, e (γ z) i = z ^ v i) ∧ ∀ t : ℝ, γ (Circle.exp (t * c)) =
          e.symm (torusOneParameter (c • fun i ↦ (v i : ℝ)) (ofAdd t)) := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, m, e, ξ, hγ, hm, hd, ht, ha, hU⟩ := hs.exists_rotated_gradient_torus_circle
  refine ⟨Φ, hi, m, e, ξ, hγ, hm, hd, ?_, ?_⟩
  · intro t x
    rw [ht, isometricFlowClosure.time_smul]
    rfl
  · intro U hu
    obtain ⟨c, v, γ, hc, hg, hmem, hinj, hz, htime⟩ := hU U hu
    exact ⟨c, v, γ, hc, hg, hmem, fun z ↦ (ha (γ z)).1, fun z ↦ (ha (γ z)).2,
      fun _ _ h ↦ hinj (eq_of_smul_eq_smul h), hz, htime⟩

assert_no_sorry torusOneParameter
assert_no_sorry torusOneParameter_apply
assert_no_sorry existsUnique_torusOneParameter
assert_no_sorry circleDirection
assert_no_sorry circleDirection_apply
assert_no_sorry injective_circleDirection
assert_no_sorry torusOneParameter_smul_intCast
assert_no_sorry exists_primitive_direction_mem
assert_no_sorry exists_injective_circle_of_torus_coordinates
assert_no_sorry IsKahlerRicciShrinker.not_forall_rotated_gradient_eq_self
assert_no_sorry IsKahlerRicciShrinker.rotated_gradient_torus_dim_pos
assert_no_sorry IsKahlerRicciShrinker.exists_rotated_gradient_torus_circle
