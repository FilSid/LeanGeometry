module

import LeanGeometry.Bridges.Kahler.ShrinkerSolitonTorus
import LeanGeometry.Bridges.Kahler.ShrinkerMomentMinimum
import LeanGeometry.Bridges.Kahler.ShrinkerMomentDirection
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry LeanGeometry.Kahler LeanGeometry.Kahler.IsKahlerRicciShrinker Set Filter
open scoped ContDiff Manifold Topology

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

section Action

variable {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]

variable {hs : IsKahlerRicciShrinker w f a} {e : G ≃ₜ* (Fin k → Circle)}
    {μ : X → (Fin k → ℝ) →L[ℝ] ℝ}


example (h : hs.IsTorusMoment e μ) (p : X) (W : Set X) (hW : W ∈ 𝓝 p) :
    ∃ U ⊆ W, p ∈ U ∧ TauCeti.IsConvexChart μ U :=
  h.exists_isConvexChart p W hW

example (h : hs.IsTorusMoment e μ) :
    (∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x)) ∧
    (∀ (g : G) (x : X), f (g • x) = f x) ∧
    (∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u,v]) ∧
    ContMDiff J 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] ℝ) ∞ μ ∧
    ∀ ξ : Fin k → ℝ, ∃ u : FunR, (∀ x, μ x ξ = u x) ∧
      (∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hs.positive.chartGradient u q z) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 :=
  ⟨h.holomorphic, h.potential_invariant, h.pairing, h.smooth, h.component⟩

end Action

variable [ConnectedSpace X]

example (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)) (m : ℕ)
        (e : isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) (ξ : Fin m → ℝ)
        (μ : X → (Fin m → ℝ) →L[ℝ] ℝ) (c : ℝ),
      (∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      DenseRange (torusOneParameter ξ) ∧
      (∀ t, e.symm (torusOneParameter ξ t) = isometricFlowClosure.time Φ hi t) ∧
      hs.IsTorusMoment e μ ∧
      (∀ x, μ x ξ = f x - c) ∧
      (∀ x, hs.positive.momentOperator f a (f - ContMDiffMap.const c) x = 0) ∧
      (∀ t : ℝ, IsCompact {x | μ x ξ ≤ t}) ∧
      IsProperMap μ ∧ IsClosed (range μ) ∧ Convex ℝ (range μ) ∧
      ∃ b : ℝ, ∀ᶠ η in 𝓝 ξ, (∀ x, (μ x ξ + b) / 2 ≤ μ x η) ∧
        (∀ x, b ≤ μ x η) ∧ (∀ t : ℝ, IsCompact {x | μ x η ≤ t}) ∧
        IsProperMap (fun x ↦ μ x η) :=
  hs.exists_rotated_gradient_momentMap

-- The same map supplies the original potential and the perturbed directions.
example [NoncompactSpace X] (hs : IsKahlerRicciShrinker w f a) :
    ∃ (m : ℕ) (μ : X → (Fin m → ℝ) →L[ℝ] ℝ) (ξ : Fin m → ℝ) (c : ℝ) (x : X),
      (∀ y, μ y ξ = f y - c) ∧ μ x ξ < 0 ∧
      ∀ W ∈ 𝓝 ξ, ∃ (b : ℝ) (v : Fin m → ℤ), 0 < b ∧ Finset.univ.gcd v = 1 ∧
        (b • fun i ↦ (v i : ℝ)) ∈ W ∧ μ x (fun i ↦ (v i : ℝ)) < 0 ∧
        IsProperMap (fun y ↦ μ y (fun i ↦ (v i : ℝ))) := by
  let := hs.positive.toEMetricSpace
  obtain ⟨_, _, m, _, ξ, μ, c, -, -, -, h, hf, hn, hK, -⟩ := hs.exists_rotated_gradient_momentMap
  obtain ⟨x, hx, -⟩ := (hs.sub_const c).range_moment (fun x ↦ by
    rw [IsPositiveForm.momentOperator_sub_const_left]
    exact hn x)
  have hneg : μ x ξ < 0 := (hf x).trans_lt hx
  refine ⟨m, μ, ξ, c, x, hf, hneg, ?_⟩
  intro W hW
  obtain ⟨b, v, hb, hg, hv, -, hu, -, hp, -⟩ := exists_primitive_moment_direction
    h.smooth.continuous hK h.exists_isConvexChart hneg hW
  exact ⟨b, v, hb, hg, hv, hu, hp⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.IsTorusMoment
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.IsTorusMoment.holomorphic
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.IsTorusMoment.potential_invariant
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.IsTorusMoment.pairing
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.IsTorusMoment.smooth
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.IsTorusMoment.component
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.IsTorusMoment.exists_isConvexChart
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_rotated_gradient_momentMap
