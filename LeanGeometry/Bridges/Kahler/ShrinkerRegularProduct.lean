module

public import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousProjection
public import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrderedProduct
public import LeanGeometry.Geometry.Kahler.ProductShrinker
public import LeanGeometry.Geometry.Kahler.ProductRegularFiber
import LeanGeometry.Geometry.Kahler.GaussianPotential
import LeanGeometry.Bridges.Kahler.HorizontalBackwardCoordinates
import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected

/-! # Splitting from the regular-base volume argument

A homogeneous projection supplies the local volume rigidity, and hence
the smooth parallel projection of the rescaled limit. Integrating the
horizontal frame gives the Euclidean coordinates. Every regular fiber
of the original map fills an entire slice of the resulting product, so
a single such fiber suffices for compactness of the other factor.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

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

/-- The splitting over a homogeneous projection with conull regular
preimage. The input map need not be injectively embedded, a submersion
over all values, or the final Euclidean coordinate. -/
theorem exists_product_of_homogeneous_projection (hs : IsKahlerRicciShrinker w f a)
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
        (rate j : ℂ) * i (π (e.val.symm z)) j)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π i d :=
        hs.hasConcaveProjectionDensities_of_regular_fibers hR Φ hγ hπ honto hh hC) :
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
        (fun x ↦ (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2) atTop := by
  let τ : Fin n ≃ Fin d ⊕ Fin (n - d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_sub_of_le hd])
  obtain ⟨c, G, p, hp, hl, -, -, hG, hlim⟩ :=
    hs.parallel_limit_of_homogeneous_projection hR Φ hγ τ hπ honto hi hh hregular hC rate hRate hlog
  let := hs.simplyConnectedSpace hR
  obtain ⟨s, r, Z, hZ, hhol, hrot, hDs, hDr, hss, hrr, hsr, hdZ, hn⟩ :=
    hs.exists_holomorphic_coordinates_of_limit G p hp hG (d := d) (fun e z hz ↦
      ⟨((hlim e).2.1 z hz).1, ((hlim e).2.1 z hz).2.1, ((hlim e).2.1 z hz).2.2.1⟩)
  obtain ⟨C, hm, b, σ, φ, hb, hprod, hφ, -⟩ :=
    hs.exists_holomorphic_product_of_coordinates s r Z hZ hhol hrot hDs hDr hss hrr hsr hdZ
  let := C
  have hconn : ConnectedSpace N(Z) :=
    (Prod.snd_surjective.comp φ.surjective).connectedSpace (continuous_snd.comp φ.continuous)
  have hslice (y) (hy : y ∈ regularValues n d π i) :=
    hprod.image_regular_fiber hs.positive hπ.continuous hy (fun e z hz _ ↦ hh e z hz)
      (hπ.isCompact_preimage isCompact_singleton)
      ⟨preimage_singleton_nonempty.mpr (honto y), hC y hy⟩
  have hcompact : CompactSpace N(Z) := by
    obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
    let e := achart V(n) x
    have hx : x ∈ (euclideanChart e).source := mem_chart_source _ _
    have hne : (potentialDomain e ⊤ : Set (EuclideanSpace ℂ (Fin n))).Nonempty :=
      ⟨_, (euclideanChart e).map_source hx, Set.mem_univ _⟩
    obtain ⟨v, -, hv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((potentialDomain e ⊤).isOpen.measure_ne_zero volume hne) (hregular e)
    exact (hslice _ hv).2
  obtain ⟨F, hF, hsF⟩ := hprod.shrinker_slice hs hb 0
  have hquad (x : X) : 2 * G x = a * ∑ j, ‖(φ x).1 j‖ ^ 2 := by
    rw [hφ, hn]
  have hq (x : X) : 2 * p x = ∑ j, ‖(φ x).1 j‖ ^ 2 := by
    rw [hp, ← mul_div_assoc, hquad, mul_comm a, mul_div_cancel_right₀ _ hs.scale_pos.ne']
  refine ⟨N(Z), inferInstance, inferInstance, hcompact, hconn, C, hm, b, F, σ, φ, hsF,
    hprod, fun g _ hz v ↦ hprod.ricci_nonneg hs.positive hb hR g hz v, ?_,
    fun y hy ↦ (hslice y hy).1, c, ?_⟩
  · intro x
    rw [hF]
    exact hprod.potential_eq_gaussian_add_slice_of_projected_gradient hs.positive f G p a
      hquad hq (fun e z hz ↦ ((hlim e).2.1 z hz).2.2.1) x
  · have he : (fun x ↦ (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2) = ⇑G := by
      funext x
      linarith only [hquad x]
    rwa [he]

end LeanGeometry.Kahler.IsKahlerRicciShrinker
