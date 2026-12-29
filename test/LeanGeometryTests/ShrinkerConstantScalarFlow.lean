module

import LeanGeometry.Bridges.Kahler.ConstantScalarFlow
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Ring

/-! The flow and the Ricci sign require only the shrinker and constant scalar curvature. -/

open LeanGeometry.Kahler KAWA Set Real Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a s : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n

example (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = s) :
    ∃ (c : ℝ) (Φ : Flow ℝ X),
      (∀ x, hs.positive.gradientSq f x = 2 * a * f x - c) ∧
      ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let F := fun r ↦ q.val ∘ Φ r ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z)) ∧
      (∀ x t, HasDerivAt (fun r ↦ f (Φ r x)) (2 * a * f (Φ t x) - c) t) ∧
      (∀ t x, f (Φ t x) = c / (2 * a) + exp (2 * a * t) * (f x - c / (2 * a))) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v : V,
        (∀ t, HasDerivAt (fun r ↦ pullbackPairing w (Φ r) e z u v)
          (2 * (exp (2 * a * t) * (ddC n X f).val e z ![u,v])) t) ∧
        (∀ t, a * pullbackPairing w (Φ t) e z u v =
          hs.positive.ricci.val e z ![u,v] + exp (2 * a * t) * (ddC n X f).val e z ![u,v]) ∧
        Tendsto (fun t ↦ a * pullbackPairing w (Φ t) e z u v) atBot
          (𝓝 (hs.positive.ricci.val e z ![u,v])) :=
  hs.exists_gradient_flow_of_constant_scalar hc

example (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = s) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (v : V) : 0 ≤ hs.positive.ricci.val e z ![v,Complex.I • v] :=
  hs.ricci_nonneg_of_constant_scalar_via_flow hc e hz v

-- At scale one shift f to Hamilton normalization. Here R is the real scalar.
example (hs : IsKahlerRicciShrinker w f 1) (hc : ∀ x, hs.positive.scalar x = s) :
    ∃ (b : ℝ) (Φ : Flow ℝ X),
      let F := fun x ↦ f x + b
      let R := 2 * s
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ x, R + hs.positive.gradientSq f x = 2 * F x) ∧
      (∀ x t, HasDerivAt (fun r ↦ F (Φ r x)) (2 * F (Φ t x) - R) t) ∧
      (∀ t x, F (Φ t x) = R / 2 + exp (2 * t) * (F x - R / 2)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v : V, ∀ t,
        pullbackPairing w (Φ t) e z u v =
          hs.positive.ricci.val e z ![u,v] + exp (2 * t) * (ddC n X f).val e z ![u,v] := by
  obtain ⟨c,Φ,hid,_,hγ,_,hode,hp,hform⟩ := hs.exists_gradient_flow_of_constant_scalar hc
  refine ⟨s - c / 2,Φ,hγ,?_,?_,?_,?_⟩
  · intro x
    rw [hid]
    ring
  · intro x t
    convert (hode x t).add_const (s - c / 2) using 1
    ring
  · intro t x
    simp only [hp, mul_one]
    ring
  · intro e z hz u v t
    simpa only [one_mul, mul_one] using (hform e z hz u v).2.1 t

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_gradient_flow_of_constant_scalar
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_nonneg_of_constant_scalar_via_flow
