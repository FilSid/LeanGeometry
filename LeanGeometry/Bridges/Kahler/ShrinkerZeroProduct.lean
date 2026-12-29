module

public import LeanGeometry.Bridges.Kahler.ShrinkerProjectionLimit
public import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrderedProduct
public import LeanGeometry.Geometry.Kahler.ProductShrinker
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import LeanGeometry.Bridges.Kahler.HorizontalBackwardProper

/-! # Splitting a simply connected Kähler shrinker

Use the parallel projection of the rescaled limit to build a product
with a compact zero fiber. The second potential is the restriction of
the given potential. The zero fiber atlas and metric remain explicit
for applications to deck transformations.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Filter Set
open scoped ContDiff Manifold Topology

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "N(" Z ")" => {x // Z x = 0}
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [SimplyConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- A product whose central slice is the actual embedded compact
zero fiber of the limit coordinates. -/
theorem exists_zero_fiber_product (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (c : ℝ) (Φ : Flow ℝ X) (G : X → ℝ) (d : ℕ) (Z : X → V(d)), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c)) G atTop ∧
      (∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2) ∧
      CompactSpace N(Z) ∧ ConnectedSpace N(Z) ∧
      ∃ C : ChartedSpace V(n - d) N(Z), letI := C
        ∃ _ : IsManifold I(n - d) ω N(Z),
        ∃ (b : ↥(closedForms (n - d) N(Z))) (F : C^∞⟮𝓘(ℝ, V(n - d)), N(Z); ℝ⟯)
          (σ : Fin n ≃ Fin d ⊕ Fin (n - d)) (φ : X ≃ₜ V(d) × N(Z))
          (hb : IsKahlerRicciShrinker b F a),
          (∀ y, F y = f y.val) ∧
          (∀ (g : Chart (n - d) N(Z)) z, z ∈ g.val.target →
            ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
          IsHolomorphicProduct w b σ φ ∧ (∀ x, (φ x).1 = Z x) ∧
          ∃ (P : V(n) ≃L[ℂ] (V(d) × V(n - d)))
            (A : Chart (n - d) N(Z) → OpenPartialHomeomorph X V(n)),
            (∀ g, IsFiberSlice Z 0 P (A g) g.val) ∧
            ∀ (g : Chart (n - d) N(Z)) (q : Chart n X) (v : V(n - d)),
              v ∈ g.val.target → (g.val.symm v).val ∈ q.val.source →
              ∀ u t, b.val g v ![u,t] = w.val q (q.val (g.val.symm v).val)
                ![fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v u,
                  fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v t] := by
  obtain ⟨c, Φ, G, p, d, hd, hγ, hp, -, hl, -, -, hG, hP⟩ := hs.exists_smooth_projection hR
  obtain ⟨-, -, s, r, Z, hZ, hhol, hrot, hDs, hDr, hss, hrr, hsr, hdZ, hn, -, -, -, hcompact⟩ :=
    hs.exists_proper_coordinates_of_limit hR Φ hγ G p hl hp hG hP
  obtain ⟨C, hm, b, σ, φ, hb, hprod, hφ, P, A, hA, hpair, hzero⟩ :=
    hs.exists_holomorphic_product_of_coordinates s r Z hZ hhol hrot hDs hDr hss hrr hsr hdZ
  let := C
  have hconn : ConnectedSpace N(Z) :=
    (Prod.snd_surjective.comp φ.surjective).connectedSpace (continuous_snd.comp φ.continuous)
  obtain ⟨F, hF, hsF⟩ := hprod.shrinker_slice hs hb 0
  refine ⟨c, Φ, G, d, Z, hd, hγ, hl, hn, hcompact, hconn, C, hm, b, F, σ, φ, hsF,
    fun y ↦ (hF y).trans (congrArg f (hzero y)), ?_, hprod, hφ, P, A, hA, hpair⟩
  exact fun g _ hz v ↦ hprod.ricci_nonneg hs.positive hb hR g hz v

/-- Xu–Zhang Theorem 1.2 under simple connectivity. Both the Ricci sign
and the shrinking equation hold on the same compact Kähler factor. -/
theorem exists_product_of_simplyConnected (hs : IsKahlerRicciShrinker w f a)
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
  obtain ⟨_, _, _, d, Z, hd, -, -, -, hc, hconn, C, hm, b, F, σ, φ, hb, -, hr, hprod, -⟩ :=
    hs.exists_zero_fiber_product hR
  exact ⟨d, hd, N(Z), inferInstance, inferInstance, hc, hconn, C, hm, b, F, σ, φ, hb, hprod, hr⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
