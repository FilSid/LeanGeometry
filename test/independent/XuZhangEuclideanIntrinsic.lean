module

import LeanGeometry.Bridges.Kahler.HorizontalEuclidean
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import LeanGeometry.Bridges.Kahler.ShrinkerRegularGeometry
import LeanGeometry.Geometry.Kahler.EuclideanLeafMetric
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

local notation "E(" k ")" => EuclideanSpace ℂ (Fin k)

private theorem shrinker_leaf_with_intrinsic_client (hs : IsKahlerRicciShrinker w f a)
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
        (∀ b u v : E(d),
          fderiv ℝ (fderiv ℝ (p ∘ σ ∘ (euclideanModelEquiv d).symm)) b u v = ⟪u,v⟫ ∧
          fderiv ℝ (fderiv ℝ (G ∘ σ ∘ (euclideanModelEquiv d).symm)) b u v = a * ⟪u,v⟫) ∧
        (∀ b v : E(d), ∃ γ : ℝ → E(d),
          ContDiff ℝ ∞ γ ∧ γ 0 = b ∧ (∀ t, deriv γ t = v) ∧ (∀ t, deriv (deriv γ) t = 0) ∧
          ∀ Ω : Set ℝ, IsOpen Ω → IsPreconnected Ω → (0 : ℝ) ∈ Ω →
            ∀ η : ℝ → E(d), η 0 = b → deriv η 0 = v → DifferentiableOn ℝ η Ω →
              DifferentiableOn ℝ (deriv η) Ω → (∀ t ∈ Ω, deriv (deriv η) t = 0) → EqOn η γ Ω) ∧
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
  refine ⟨σ,hcont,hclosed,hx,hZ,hsq,?_,?_,?_,?_⟩
  · let q := p ∘ σ ∘ (euclideanModelEquiv d).symm
    have hq (b : E(d)) : 2 * q b = ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hsq _
    have he : G ∘ σ ∘ (euclideanModelEquiv d).symm = a • q := by
      funext b
      simp only [q, Function.comp_apply, Pi.smul_apply, smul_eq_mul, hp]
      rw [mul_div_cancel₀ _ hs.scale_pos.ne']
    intro b u v
    have h := fderiv_fderiv_eq_inner_of_two_mul_eq_norm_sq hq b u v
    refine ⟨h,?_⟩
    have hscale : fderiv ℝ (fderiv ℝ (a • q)) = a • fderiv ℝ (fderiv ℝ q) := by
      rw [fderiv_const_smul_field a]
      exact fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ q) a
    rw [he,hscale]
    exact congrArg (a * ·) h
  · intro b v
    obtain ⟨γ,hγs,h0,hv,ha⟩ := exists_contDiff_deriv_eq_const b v
    refine ⟨γ,hγs,h0,hv,ha,?_⟩
    intro Ω ho hc hz η hη hη' he he' hacc
    have hl := eqOn_add_sub_smul_of_deriv_deriv_eq_zero ho hc he he' hacc hz
    have hld := (hγs.differentiable (by simp)).differentiableOn (s := Ω)
    have hld' : DifferentiableOn ℝ (deriv γ) Ω := by
      rw [show deriv γ = fun _ ↦ v from funext hv]
      exact differentiableOn_const _
    have hl' := eqOn_add_sub_smul_of_deriv_deriv_eq_zero ho hc hld hld' (fun t _ ↦ ha t) hz
    rw [hη,hη'] at hl
    rw [h0,hv] at hl'
    exact hl.trans hl'.symm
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
assert_no_sorry shrinker_leaf_with_intrinsic_client
#print axioms IsPositiveForm.exists_euclidean_horizontal_leaf
#print axioms shrinker_leaf_with_intrinsic_client

assert_no_sorry fderiv_fderiv_eq_inner_of_two_mul_eq_norm_sq
assert_no_sorry exists_contDiff_deriv_eq_const
assert_no_sorry eqOn_add_sub_smul_of_deriv_deriv_eq_zero
#print axioms fderiv_fderiv_eq_inner_of_two_mul_eq_norm_sq
#print axioms exists_contDiff_deriv_eq_const
#print axioms eqOn_add_sub_smul_of_deriv_deriv_eq_zero
