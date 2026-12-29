module

import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Filter Set
open scoped Manifold ContDiff

universe u
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "V(" j ")" => (Fin j → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

-- The same projection labels the entire slice and supplies the derivative
-- that kills precisely the kernel of the global parallel endomorphism.
example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (π : X → V(d)) (p : FunR)
      (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace V(n - d) M)
      (_ : IsManifold 𝓘(ℂ, V(n - d)) ω M) (b : ↥(closedForms (n - d) M))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), M; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × M) (hb : IsKahlerRicciShrinker b F a),
      d ≤ n ∧ IsProperMap π ∧ Function.Surjective π ∧ ContMDiff 𝓘(ℂ, V(n)) 𝓘(ℂ, V(d)) ω π ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n - d) M) z, z ∈ g.val.target → ∀ v,
        0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      (∀ x, (φ x).1 = π x) ∧
      (∀ y, φ '' (π ⁻¹' {y}) = {y} ×ˢ (univ : Set M)) ∧
      (∀ x, f x = a * p x + F (φ x).2) ∧
      (∀ x, 2 * p x = ∑ j, ‖π x j‖ ^ 2) ∧
      ∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
        let A := fun x ↦ (metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)
        let P := fun x (v : E) ↦ T (A x *ᵥ S v)
        (A y) ^ 2 = A y ∧ (A y).trace = (d : ℂ) ∧
        (∀ v, A y *ᵥ v = 0 ↔ fderiv ℂ (π ∘ e.val.symm) (S y) v = 0) ∧
        (∀ v, chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v = P y v) ∧
        (∀ u v, chartRealCovDeriv w e (fun x ↦ P x v) y u =
          P y (chartRealConnection w e y u v)) ∧
        (∀ u v t, chartRealCurvature w e y u v (P y t) = 0) := by
  obtain ⟨d, _, π, hd, -, hp, ho, hm, -, -, hc, -, -, -, -,
    _, -, -, -, -, -, -, -, -, -,
    G, p, hpg, -, hn, -, hgeom, M, t, h3, hK, hconn, C, hM, b, F, σ,
    φ, hb, hprod, hRic, hpot, hφ, hslice, -, -, hess, hlim⟩ :=
    hs.exists_aligned_joint_projection hR
  refine ⟨d, π, p, M, t, h3, hK, hconn, C, hM, b, F, σ, φ, hb, hd, hp, ho, hm, hc, hprod,
    hRic, hφ, hslice, ?_, hn, ?_⟩
  · intro x
    rw [hpot, hpg, mul_div_cancel₀ _ hs.scale_pos.ne', hlim]
  intro e y hy A P
  obtain ⟨hid, ht, -, -, -, -, hk, -⟩ := (hgeom e).2.1 (S y) hy
  have hA := (hgeom e).2.2 y hy
  exact ⟨hid, ht, hk, hess e y hy, fun u v ↦ (hA u v 0).1, fun u v t ↦ (hA u v t).2⟩

assert_no_sorry IsKahlerRicciShrinker.exists_aligned_joint_projection
assert_no_sorry IsKahlerRicciShrinker.exists_joint_projection
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_aligned_joint_projection
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_joint_projection
