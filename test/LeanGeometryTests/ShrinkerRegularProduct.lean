module

import LeanGeometry.Bridges.Kahler.ShrinkerRegularProduct
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Set MeasureTheory Matrix
open scoped ContDiff Manifold Topology

universe u
local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
local notation "N(" Z ")" => {x // Z x = 0}
variable {n d m : ℕ} {X : Type u} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → V(m)}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : d ≤ n) (hπ : IsProperMap π) (honto : Function.Surjective π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * i (π (e.val.symm z)) j) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace V(n - d) M)
      (_ : IsManifold I(n - d) ω M) (b : ↥(closedForms (n - d) M))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), M; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × M) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n - d) M) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      (∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2) ∧
      (∀ y ∈ regularValues n d π i, ∃ z, φ '' (π ⁻¹' {y}) = {z} ×ˢ (univ : Set M)) ∧
      ∃ c : ℝ, TendstoLocallyUniformly
        (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c))
        (fun x ↦ (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2) atTop :=
  hs.exists_product_of_homogeneous_projection hR Φ hγ hd hπ honto hi hh hregular hC rate hRate

assert_no_sorry IsKahlerRicciShrinker.exists_product_of_homogeneous_projection
