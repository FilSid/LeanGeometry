module

import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrderedProduct
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example [Nonempty X]
    (hs : IsKahlerRicciShrinker w f a) (s r : Fin d → FunR) (Z : X → V(d))
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hs.positive.chartGradient (r i) e z = I • hs.positive.chartGradient (s i) e z)
    (hpar : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0)
    (hrot : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0)
    (hss : ∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0)
    (hdZ : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient (s i) e z) = Pi.single i 1) :
    ∃ c : ChartedSpace V(n - d) N(Z), letI := c
      IsManifold 𝓘(ℂ, V(n - d)) ω N(Z) ∧
      ∃ (b : ↥(closedForms (n - d) N(Z))) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
        (φ : X ≃ₜ V(d) × N(Z)), IsPositiveForm b ∧ IsHolomorphicProduct w b σ φ ∧
          (∀ x, (φ x).1 = Z x) ∧
          ∃ (P : V(n) ≃L[ℂ] (V(d) × V(n - d)))
            (A : Chart (n - d) N(Z) → OpenPartialHomeomorph X V(n)),
            (∀ g, IsFiberSlice Z 0 P (A g) g.val) ∧
            (∀ (g : Chart (n - d) N(Z)) (q : Chart n X) (v : V(n - d)),
              v ∈ g.val.target → (g.val.symm v).val ∈ q.val.source →
              ∀ u t, b.val g v ![u,t] = w.val q (q.val (g.val.symm v).val)
                ![fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v u,
                  fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v t]) ∧
            ∀ y : N(Z), φ.symm (0,y) = y.val :=
  hs.exists_holomorphic_product_of_coordinates s r Z hZ hhol hI hpar hrot hss hrr hsr hdZ

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_holomorphic_product_of_coordinates
