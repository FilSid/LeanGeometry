module

public import LeanGeometry.Bridges.Kahler.ShrinkerKahlerRigidity
public import LeanGeometry.Geometry.Kahler.ShrinkerFirstChern

/-! # The Fano product in Xu–Zhang Corollary 1.4

The constant-scalar proof gives a holomorphic isometry with a complex
Gaussian and a compact Fano Kähler–Einstein factor. Fano here means that
the first Chern class lies in the Kähler cone. The scalar and Laplacian
use complex traces, and the Gaussian dimension is complex.
-/

public section
namespace LeanGeometry.Kahler

open KAWA
open scoped Manifold ContDiff

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}

/-- A complete Kähler–Ricci shrinker with constant scalar curvature is
holomorphically isometric to a centered complex Gaussian times a compact
Fano Kähler–Einstein manifold. The compact factor carries the same
soliton scale, and its constant potential is the additive constant in the
potential of the product. -/
theorem IsKahlerRicciShrinker.exists_fano_kahler_einstein_product_of_constant_scalar
    (hs : IsKahlerRicciShrinker w f a) (hc : ∀ x, hs.positive.scalar x = c) :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (F : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯) (σ : Fin n ≃ Fin k ⊕ Fin (n - k))
      (φ : X ≃ₜ V(k) × N) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (e : Chart (n - k) N) z, z ∈ e.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val e z ![v, Complex.I • v]) ∧
      (∀ y, hb.positive.scalar y = c) ∧
      (∀ y, complexLaplacian hb.positive F y = a * (n - k : ℕ) - c) ∧
      c = a * (n - k : ℕ) ∧ hb.positive.ricci = a • b ∧
      firstChernClass b hb.positive ∈ kahlerCone (n - k) N ∧
      ∃ C : ℝ, (∀ y, F y = C) ∧ ∀ x, f x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + C := by
  obtain ⟨k, hk, N, t, h3, hcomp, hconn, chart, hm, b, F, σ, φ, hb, hprod, hRic, hsc,
    hΔ, hdim, hEinstein, ⟨C, hC⟩, hpot⟩ := hs.exists_kahler_einstein_product hc
  exact ⟨k, hk, N, t, h3, hcomp, hconn, chart, hm, b, F, σ, φ, hb, hprod, hRic, hsc,
    hΔ, hdim, hEinstein, hb.firstChernClass_mem_kahlerCone, C, hC,
    fun x ↦ (hpot x).trans (congrArg _ (hC (φ x).2))⟩

end LeanGeometry.Kahler
