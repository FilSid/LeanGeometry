module

import LeanGeometry.Bridges.Kahler.ShrinkerSubmersionProduct
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Matrix
open scoped ContDiff Manifold

universe u
local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
local notation "N(" Z ")" => {x // Z x = 0}
variable {n d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (s r : Fin d → FunR) (Z : X → V(d))
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + Complex.I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hs.positive.chartGradient (r i) e z = Complex.I • hs.positive.chartGradient (s i) e z)
    (hpar : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0)
    (hrot : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0)
    (hss : ∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0)
    (hdZ : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient (s i) e z) = Pi.single i 1)
    (hk : ∃ y, IsCompact (Z ⁻¹' {y}))
    (G p : FunR) (hg : ∀ x, G x = (a / 2) * ∑ j, ‖Z x j‖ ^ 2)
    (hn : ∀ x, 2 * p x = ∑ j, ‖Z x j‖ ^ 2)
    (hQ : ∀ (e : Chart n X) z, z ∈ e.val.target →
      hs.positive.chartGradient G e z =
        ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ hs.positive.chartGradient f e z) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace V(n - d) M)
      (_ : IsManifold I(n - d) ω M) (b : ↥(closedForms (n - d) M))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), M; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × M) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n - d) M) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      (∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2) ∧
      (∀ x, (φ x).1 = Z x) ∧ ∀ y, φ '' (Z ⁻¹' {y}) = {y} ×ˢ (univ : Set M) :=
  hs.exists_product_of_parallel_submersion hR s r Z hZ hhol hI hpar hrot hss hrr hsr hdZ hk G p hg hn hQ

assert_no_sorry IsKahlerRicciShrinker.exists_product_of_parallel_submersion
