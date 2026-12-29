module

public import LeanGeometry.Bridges.Kahler.ShrinkerRegularProduct
public import LeanGeometry.Bridges.Kahler.ShrinkerFibration

/-! # The regular-fiber argument for a nonnegative Ricci shrinker

Construct the homogeneous map by whole-space estimates. Starting from
this map, apply the regular-base proof and obtain a compact factor from
a regular fiber. The given potential splits with the same isometry.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Set MeasureTheory
open scoped ContDiff Manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- Xu–Zhang Theorem 1.2. The Euclidean factor has the original scale,
and the potential of the compact factor is the restriction to its slice. -/
theorem exists_product_via_regular_fibers (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ d : ℕ, d ≤ n ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(n - d) Y)
      (_ : IsManifold I(n - d) ω Y) (b : ↥(closedForms (n - d) Y))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), Y; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × Y) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n - d) Y) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      ∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2 := by
  obtain ⟨d, Φ, π, hd, hγ, hπ, ho, -, hh, -, hC, hr, hRate, -⟩ :=
    hs.exists_homogeneous_submersion hR
  obtain ⟨Y, t, h3, hc, hy, C, hm, b, F, σ, φ, hb, hprod, hRic, hpot, -⟩ :=
    hs.exists_product_of_homogeneous_projection hR Φ hγ hd hπ ho
      (continuous_id (X := V(d))) hh
      (fun _ ↦ ae_of_all _ fun _ ↦ by rw [hr]; exact mem_univ _)
      (fun y _ ↦ (hC y).2.2) (fun _ ↦ a) hRate
  exact ⟨d, hd, Y, t, h3, hc, hy, C, hm, b, F, σ, φ, hb, hprod, hRic, hpot⟩

/-- A point of positive definite Ricci curvature excludes any Gaussian
direction in the splitting (Xu–Zhang Corollary 1.3). -/
theorem compactSpace_via_regular_fibers (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hp : ∃ (e : Chart n X) (z : V(n)), z ∈ e.val.target ∧
      ∀ v : V(n), v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v]) :
    CompactSpace X := by
  obtain ⟨d, -, Y, t, h3, hc, hy, C, hm, b, F, σ, φ, hb, hprod, -⟩ :=
    hs.exists_product_via_regular_fibers hR
  exact hprod.compactSpace_of_ricci_pos hs.positive hb.positive hp

end LeanGeometry.Kahler.IsKahlerRicciShrinker
