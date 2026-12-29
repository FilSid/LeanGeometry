module

public import LeanGeometry.Bridges.Kahler.ShrinkerZeroProduct
public import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected

/-! # Holomorphic isometric splitting under nonnegative Ricci curvature

This proof uses the whole-space weighted projection argument for the
limit, including on the universal covering. The resulting factor is a
compact connected shrinker of complementary complex dimension.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA
open scoped ContDiff Manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- Xu–Zhang Theorem 1.2 via the whole-space projection. The statement
includes both the compact and purely Gaussian endpoints. -/
theorem exists_product_via_global_projection (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ d : ℕ, d ≤ n ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(n - d) Y)
      (_ : IsManifold I(n - d) ω Y) (b : ↥(closedForms (n - d) Y))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), Y; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × Y) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
        ∀ (g : Chart (n - d) Y) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v] := by
  let := hs.simplyConnectedSpace hR
  exact hs.exists_product_of_simplyConnected hR

/-- A point of positive definite Ricci curvature excludes any Gaussian
direction in the splitting (Xu–Zhang Corollary 1.3). -/
theorem compactSpace_via_product (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hp : ∃ (e : Chart n X) (z : V(n)), z ∈ e.val.target ∧
      ∀ v : V(n), v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v]) :
    CompactSpace X := by
  obtain ⟨d, -, Y, t, h3, hc, hy, C, hm, b, F, σ, φ, hb, hprod, -⟩ :=
    hs.exists_product_via_global_projection hR
  exact hprod.compactSpace_of_ricci_pos hs.positive hb.positive hp

end LeanGeometry.Kahler.IsKahlerRicciShrinker
