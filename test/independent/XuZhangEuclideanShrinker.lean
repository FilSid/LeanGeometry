module

import LeanGeometry.Bridges.Kahler.HorizontalEuclidean
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import LeanGeometry.Bridges.Kahler.ShrinkerRegularGeometry
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Set Complex Filter
open scoped Manifold ContDiff RealInnerProductSpace

universe u
local notation "V(" k ")" => (Fin k → ℂ)
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

private theorem shrinker_leaf_client (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v,I • v]) :
    ∃ (d : ℕ) (π : X → V(d)) (G p : FunR) (Φ : Flow ℝ X) (c : ℝ), d ≤ n ∧ IsProperMap π ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c)) G atTop ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      (∀ x, p x = G x / a) ∧ (∀ x, G x = (a / 2) * ∑ i, ‖π x i‖ ^ 2) ∧
      ∀ x : X, ∃ σ : V(d) → X, Continuous σ ∧ IsClosed (range σ) ∧
        σ (π x) = x ∧ (∀ b, π (σ b) = b) ∧
        (∀ b, 2 * p (σ b) = ∑ i, ‖b i‖ ^ 2) ∧
        (∀ (e : Chart n X) b, σ b ∈ e.val.source →
          let z := e.val (σ b)
          let D := fderiv ℂ (π ∘ e.val.symm) z
          let J := fderiv ℂ (e.val ∘ σ) b
          ContDiffAt ℂ ω (e.val ∘ σ) b ∧ (∀ v, D (J v) = v) ∧
          (∀ v, v ∈ range J ↔ ∀ k, D k = 0 → realMetricPairing (w.val e z) (T k) (T v) = 0) ∧
          (∀ v u, realMetricPairing (w.val e z) (T (J v)) (T (J u)) =
            ⟪euclideanModelEquiv d v, euclideanModelEquiv d u⟫)) ∧
        ∀ (Ω : Set ℝ), IsOpen Ω → IsPreconnected Ω → ∀ γ : ℝ → X, ContinuousOn γ Ω →
          (∀ t ∈ Ω, ∀ e : Chart n X, γ t ∈ e.val.source →
            let z := e.val (γ t)
            let D := fderiv ℂ (π ∘ e.val.symm) z
            DifferentiableAt ℝ (e.val ∘ γ) t ∧
            ∀ v k, D k = 0 → realMetricPairing (w.val e z) (T k) (T (fderiv ℝ (e.val ∘ γ) t v)) = 0) →
          (0 : ℝ) ∈ Ω → γ 0 = x → (1 : ℝ) ∈ Ω → γ 1 ∈ range σ := by
  obtain ⟨d, Φ, π, hd, hγ, hπ, ho, -, hh, -, hC, hr, hRate, -, ⟨c, hRad⟩,
    _, _, _, _, _, _, _, hlog, -⟩ := hs.exists_direct_image_submersion hR
  obtain ⟨G, p, hp, hrad, hn, _, hgeom⟩ :=
    hs.regular_geometry_of_radial_limit hR Φ hγ hd hπ ho hh hr
      (fun y ↦ (hC y).2.2) (fun _ ↦ a) hRate hRad hlog
  have hsub (e : Chart n X) (z) (hz : z ∈ e.val.target) :
      Function.Surjective (fderiv ℂ (π ∘ e.val.symm) z) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hb⟩ := (hgeom e).2.1 z hz
    intro y
    obtain ⟨v, -, hv⟩ := hb.surjOn (mem_univ y)
    exact ⟨v,hv⟩
  have hl : TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c)) G atTop := by
    rwa [show ⇑G = (fun y ↦ (a / 2) * ∑ i, ‖π y i‖ ^ 2) from funext hrad]
  refine ⟨d, π, G, p, Φ, c, hd, hπ, hγ, hl, hC, hp, hrad, fun x ↦ ?_⟩
  obtain ⟨σ,hcont,hclosed,hx,hZ,hsq,hmetric,hplot⟩ :=
    hs.positive.exists_euclidean_horizontal_leaf.{0, u} hs.complete hR π hh p hn hsub
      (fun e z hz ↦ ((hgeom e).2.1 z hz).1) x
  refine ⟨σ,hcont,hclosed,hx,hZ,hsq,?_,?_⟩
  · intro e b hb z D J
    obtain ⟨ha,hD,hJ,hi⟩ := hmetric e b hb
    obtain ⟨-, -, -, -, -, -, -, horth, -, -⟩ := (hgeom e).2.1 z (e.val.map_source hb)
    refine ⟨ha,hD,?_,hi⟩
    intro v
    rw [← horth]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨J t,(hJ (J t)).symm.trans (congrArg J (hD t))⟩
    · rintro ⟨t,rfl⟩
      exact ⟨D t,hJ t⟩
  · intro Ω ho hc γ hγ hvel h0 he h1
    refine hplot ℝ Ω ho hc γ hγ ?_ 0 h0 ⟨π x,hx.trans he.symm⟩ 1 h1
    intro t ht e he
    obtain ⟨hd,hv⟩ := hvel t ht e he
    obtain ⟨hP, -, -, -, -, -, -, horth, -, -⟩ :=
      (hgeom e).2.1 _ (e.val.map_source he)
    refine ⟨hd,fun v ↦ ?_⟩
    obtain ⟨b,hb⟩ := (horth _).mpr (hv v)
    rw [← hb, mulVec_mulVec, ← pow_two, hP]

assert_no_sorry IsPositiveForm.exists_euclidean_horizontal_leaf
assert_no_sorry shrinker_leaf_client
#print axioms IsPositiveForm.exists_euclidean_horizontal_leaf
#print axioms shrinker_leaf_client
