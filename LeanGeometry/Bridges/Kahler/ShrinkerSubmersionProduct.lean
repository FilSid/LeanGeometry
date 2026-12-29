module

public import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrderedProduct
public import LeanGeometry.Geometry.Kahler.ProductShrinker
import LeanGeometry.Geometry.Kahler.GaussianPotential

/-! # The product with prescribed Euclidean projection

Integrate the real and imaginary coordinate gradients themselves, as in
the flat factor of the de Rham argument in Xu–Zhang Theorem 1.2.
Every fiber then fills the corresponding slice. Compactness of just
one fiber suffices, and the original potential splits in these coordinates.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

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

/-- The same map is the first component of the isometry, with the
specified center for the Gaussian. No topological lifting is needed. -/
theorem exists_product_of_parallel_submersion (hs : IsKahlerRicciShrinker w f a)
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
      (∀ x, (φ x).1 = Z x) ∧ ∀ y, φ '' (Z ⁻¹' {y}) = {y} ×ˢ (univ : Set M) := by
  obtain ⟨C, hm, b, σ, φ, hb, hprod, hφ, -⟩ :=
    hs.exists_holomorphic_product_of_coordinates s r Z hZ hhol hI hpar hrot hss hrr hsr hdZ
  let := C
  have hconn : ConnectedSpace N(Z) :=
    (Prod.snd_surjective.comp φ.surjective).connectedSpace (continuous_snd.comp φ.continuous)
  have hslice (y : V(d)) : φ '' (Z ⁻¹' {y}) = {y} ×ˢ (univ : Set N(Z)) := by
    ext t
    obtain ⟨x, rfl⟩ := φ.surjective t
    simp [φ.injective.eq_iff, hφ]
  have hcompact : CompactSpace N(Z) := by
    obtain ⟨y, hy⟩ := hk
    have hc := hy.image φ.continuous
    rw [hslice] at hc
    have he : Prod.snd '' ({y} ×ˢ (univ : Set N(Z))) = univ := by
      exact Set.eq_univ_of_forall fun z ↦ ⟨(y,z), ⟨rfl, mem_univ _⟩, rfl⟩
    exact isCompact_univ_iff.mp (he ▸ hc.image continuous_snd)
  obtain ⟨F, hF, hsF⟩ := hprod.shrinker_slice hs hb 0
  have hquad (x : X) : 2 * G x = a * ∑ j, ‖(φ x).1 j‖ ^ 2 := by
    rw [hφ, hg]
    ring
  have hq (x : X) : 2 * p x = ∑ j, ‖(φ x).1 j‖ ^ 2 := by rw [hφ, hn]
  refine ⟨N(Z), inferInstance, inferInstance, hcompact, hconn, C, hm, b, F, σ, φ, hsF,
    hprod, fun g _ hz v ↦ hprod.ricci_nonneg hs.positive hb hR g hz v, ?_, hφ, hslice⟩
  intro x
  rw [hF]
  exact hprod.potential_eq_gaussian_add_slice_of_projected_gradient hs.positive f G p a hquad hq hQ x

end LeanGeometry.Kahler.IsKahlerRicciShrinker
