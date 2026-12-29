module

import LeanGeometry.Geometry.Kahler.HorizontalCoordinateRate
import LeanGeometry.Bridges.Kahler.HorizontalBackwardProper
import Mathlib.Util.AssertNoSorry

/-! The pointwise rate applies to the very same proper holomorphic map
whose zero fiber is supplied by the shrinker construction. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter Set
open scoped Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (Z : X → C)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hp : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let D := LinearMap.toMatrix' (fderiv ℂ (Z ∘ e.val.symm) z).toLinearMap
    metricMatrix (ddC n X p) e z = (1 / 2 : ℝ) • (Dᴴ * D) :=
  metricMatrix_ddC_half_sum_norm_sq Z hhol p hp e hz

assert_no_sorry LeanGeometry.Kahler.metricMatrix_ddC_half_sum_norm_sq

example (hw : IsPositiveForm w) (f G p : FunR) (Z : X → C) (a : ℝ)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hG : ∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2)
    (hp : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hgrad : hw.chartGradient G e z =
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ hw.chartGradient f e z)
    (hZ : Z (e.val.symm z) ∈ Set.range (fderiv ℂ (Z ∘ e.val.symm) z)) :
    fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) = (a : ℂ) • Z (e.val.symm z) :=
  hw.fderiv_chartGradient_eq_smul_of_projected_gradient f G p Z a hhol hG hp e hz hgrad hZ

example [T3Space X] [SimplyConnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (G p : FunR) {b : ℝ}
    (hlim : TendstoLocallyUniformly
      (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop)
    (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    ∃ Z : X → C, IsProperMap Z ∧ ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, C) ω Z ∧
      (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, C) Z x)) ∧
      0 ∈ Set.range Z ∧ CompactSpace {x // Z x = 0} ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
        fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
          (a : ℂ) * Z (e.val.symm z) j := by
  obtain ⟨_, hproper, s, _, Z, _, hhol, _, _, _, _, _, _, hdZ, hn, hm, hsub, hzero,
    hcompact⟩ := hs.exists_proper_coordinates_of_limit hR Φ hγ G p hlim hp hG hP
  let ρ (y : C) : ℝ := (a / 2) * ∑ i, ‖y i‖ ^ 2
  have hρ : Continuous ρ := continuous_const.mul
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).norm.pow 2)
  have he : ρ ∘ Z = ⇑G := by
    funext x
    change (a / 2) * ∑ i, ‖Z x i‖ ^ 2 = G x
    linarith only [hn x]
  have hpZ : IsProperMap Z := isProperMap_of_comp_of_t2 hm.continuous hρ (he.symm ▸ hproper)
  have hp' (x : X) : 2 * p x = ∑ i, ‖Z x i‖ ^ 2 := by
    rw [hp, ← mul_div_assoc, hn, mul_comm a, mul_div_cancel_right₀ _ hs.scale_pos.ne']
  refine ⟨Z, hpZ, hm, hsub, hzero, hcompact, fun e z hz j ↦ ?_⟩
  have hrange : Z (e.val.symm z) ∈ Set.range (fderiv ℂ (Z ∘ e.val.symm) z) := by
    refine ⟨∑ i, Z (e.val.symm z) i • hs.positive.chartGradient (s i) e z, ?_⟩
    simp only [map_sum, map_smul, hdZ _ e _ hz]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  exact congrFun (hs.positive.fderiv_chartGradient_eq_smul_of_projected_gradient f G p Z a hhol hn
    hp' e hz (hP e z hz).2.2 hrange) j

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_chartGradient_eq_smul_of_projected_gradient
