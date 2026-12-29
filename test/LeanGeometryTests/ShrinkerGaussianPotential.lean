module

import LeanGeometry.Geometry.Kahler.GaussianPotential
import LeanGeometry.Geometry.Kahler.ProductShrinker
import LeanGeometry.Bridges.Kahler.HorizontalBackwardProper
import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrderedProduct
import Mathlib.Util.AssertNoSorry

/-! Check the Gaussian normalization both on arbitrary products and on the
actual compact zero fiber constructed from the rescaled potential. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter Set
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "N(" Z ")" => {x // Z x = 0}

variable {n m d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(m) Y]
    {b : ↥(closedForms m Y)} {σ : Fin n ≃ Fin d ⊕ Fin m} {φ : X ≃ₜ V(d) × Y}

example (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (f : FunR) (a : ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (fun q ↦ (φ (e.val.symm q)).1) z (hw.chartGradient f e z) =
        (a : ℂ) • (φ (e.val.symm z)).1) (x : X) :
    f x = (a / 2) * (∑ i, ‖(φ x).1 i‖ ^ 2) + f (φ.symm (0, (φ x).2)) :=
  h.potential_eq_gaussian_add_slice_of_rate hw f a hRate x

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.potential_eq_gaussian_add_slice_of_rate

example (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (f G p : FunR) (a : ℝ)
    (hG : ∀ x, 2 * G x = a * ∑ i, ‖(φ x).1 i‖ ^ 2)
    (hp : ∀ x, 2 * p x = ∑ i, ‖(φ x).1 i‖ ^ 2)
    (hgrad : ∀ (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient G e z =
        ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ hw.chartGradient f e z)
    (x : X) :
    f x = (a / 2) * (∑ i, ‖(φ x).1 i‖ ^ 2) + f (φ.symm (0, (φ x).2)) :=
  h.potential_eq_gaussian_add_slice_of_projected_gradient hw f G p a hG hp hgrad x

assert_no_sorry
  LeanGeometry.Kahler.IsHolomorphicProduct.potential_eq_gaussian_add_slice_of_projected_gradient

end

example [T3Space X] [SimplyConnectedSpace X] {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (G p : FunR) {c : ℝ}
    (hlim : TendstoLocallyUniformly
      (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c)) G atTop)
    (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    ∃ Z : X → V(d), (∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2) ∧ CompactSpace N(Z) ∧
      ∃ C : ChartedSpace V(n - d) N(Z), letI := C
        ∃ _ : IsManifold I(n - d) ω N(Z),
        ∃ (b : ↥(closedForms (n - d) N(Z))) (F : C^∞⟮𝓘(ℝ, V(n - d)), N(Z); ℝ⟯)
          (σ : Fin n ≃ Fin d ⊕ Fin (n - d)) (φ : X ≃ₜ V(d) × N(Z)),
          IsKahlerRicciShrinker b F a ∧ IsHolomorphicProduct w b σ φ ∧
          (∀ x, (φ x).1 = Z x) ∧ (∀ y, F y = f y.val) ∧
          ∀ x, f x = (a / 2) * (∑ i, ‖Z x i‖ ^ 2) + F (φ x).2 := by
  obtain ⟨-, -, s, r, Z, hZ, hhol, hrot, hDs, hDr, hss, hrr, hsr, hdZ, hn, -, -, -, hc⟩ :=
    hs.exists_proper_coordinates_of_limit hR Φ hγ G p hlim hp hG hP
  obtain ⟨C, hm, b, σ, φ, hb, hprod, hφ, -, -, -, -, hzero⟩ :=
    hs.exists_holomorphic_product_of_coordinates s r Z hZ hhol hrot hDs hDr hss hrr hsr hdZ
  let := C
  obtain ⟨F, hF, hsF⟩ := hprod.shrinker_slice hs hb 0
  refine ⟨Z, hn, hc, C, hm, b, F, σ, φ, hsF, hprod, hφ,
    fun y ↦ (hF y).trans (congrArg f (hzero y)), fun x ↦ ?_⟩
  have hnφ (y : X) : 2 * G y = a * ∑ i, ‖(φ y).1 i‖ ^ 2 := by rw [hφ, hn]
  have hpφ (y : X) : 2 * p y = ∑ i, ‖(φ y).1 i‖ ^ 2 := by
    rw [hp, ← mul_div_assoc, hnφ, mul_comm a, mul_div_cancel_right₀ _ hs.scale_pos.ne']
  rw [← hφ x, hF]
  exact hprod.potential_eq_gaussian_add_slice_of_projected_gradient hs.positive f G p a hnφ hpφ
    (fun e z hz ↦ (hP e z hz).2.2) x
