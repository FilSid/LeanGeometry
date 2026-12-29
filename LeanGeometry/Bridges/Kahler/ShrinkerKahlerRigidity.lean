module

public import LeanGeometry.Bridges.Kahler.ShrinkerRegularSplitting
public import LeanGeometry.Geometry.Kahler.ProductEinstein
import LeanGeometry.Bridges.Kahler.ConstantScalarFlow

/-! # The complex splitting in the proof of Xu–Zhang Corollary 1.4

The dimension k counts complex Gaussian coordinates. The scalar c and
Laplacian here are complex traces, as in the last equation of the proof.
At scale one this gives ΔF = n − k − c. The real Riemannian scalar of
the same metric is twice c.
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

/-- The proof of Corollary 1.4 gives a holomorphic isometry with a
complex Gaussian times a compact Kähler–Einstein manifold. The trace
and potential identities refer to this same factor. -/
theorem IsKahlerRicciShrinker.exists_kahler_einstein_product (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = c) :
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
      (∃ C : ℝ, ∀ y, F y = C) ∧
      ∀ x, f x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + F (φ x).2 := by
  obtain ⟨k, hk, N, t, h3, hcomp, hconn, C, hm, b, F, σ, φ, hb, hprod, hRic, hpot⟩ :=
    hs.exists_product_via_regular_fibers
      (fun e _ hz ↦ hs.ricci_nonneg_of_constant_scalar_via_flow hc e hz)
  have hsc (y : N) : hb.positive.scalar y = c := by
    have h := hprod.scalar_eq hs.positive hb.positive (φ.symm (0,y))
    rw [hc, φ.apply_symm_apply] at h
    exact h.symm
  have hK : IsKahler b := hb.positive
  have hF := hb.equation
  rw [hb.positive.ricci_eq] at hF
  have hscalar : ∀ y, scalarCurvature b hK y = c := by
    simpa only [hb.positive.scalar_eq] using hsc
  have hΔ (y : N) : complexLaplacian hK F y = a * (n - k : ℕ) - c := by
    have h := congrArg (metricTrace hK) hF
    rw [map_add, map_smul] at h
    have hy : scalarCurvature b hK y + complexLaplacian hK F y = a * metricTrace hK b y :=
      congrArg (fun u : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯ ↦ u y) h
    rw [hscalar, metricTrace_self] at hy
    exact eq_sub_of_add_eq' hy
  obtain ⟨he, hconst⟩ := einstein_of_constant_scalar hK hF hscalar
  obtain ⟨y⟩ := hconn.toNonempty
  have hc' : c = a * (n - k : ℕ) := by
    have h := hscalar y
    change metricTrace hK (ricciForm b hK) y = c at h
    rw [he, map_smul] at h
    have hy : a * metricTrace hK b y = c := h
    rwa [metricTrace_self, eq_comm] at hy
  obtain ⟨c₀, hc₀⟩ := hconst y
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hc₀
  exact ⟨k, hk, N, t, h3, hcomp, hconn, C, hm, b, F, σ, φ, hb, hprod, hRic, hsc, hΔ, hc',
    by rwa [hb.positive.ricci_eq], ⟨c₀, fun q ↦ hc₀ q (Set.mem_univ q)⟩, hpot⟩

end LeanGeometry.Kahler
