module

import LeanGeometry.Geometry.Kahler.GradientHolomorphic
import LeanGeometry.Geometry.Kahler.RicciShrinker
import Mathlib.Util.AssertNoSorry

/-! On a shrinker the time maps have complex C² spatial regularity, and
their real differentials commute with the complex structure. -/

open LeanGeometry.Kahler KAWA Set Filter
open scoped ContDiff Manifold Topology NNReal

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example (F : ℝ → V → V) (G : V → V) {z : V} {a b : ℝ} {K : ℝ≥0}
    (hF : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    (hG : ∀ t ∈ Ioo a b, DifferentiableAt ℂ G (F t z))
    (hK : ∀ t ∈ Ioo a b, ‖fderiv ℂ G (F t z)‖ ≤ K)
    (hd : ∀ t ∈ Ioo a b, ∀ᶠ y in 𝓝 z, HasDerivAt (fun s ↦ F s y) (G (F t y)) t)
    (hz : (0 : ℝ) ∈ Ioo a b) (hi : F 0 = id) {t : ℝ} (ht : t ∈ Ioo a b) (v : V) :
    fderiv ℝ (F t) z (Complex.I • v) = Complex.I • fderiv ℝ (F t) z v := by
  apply gradient_variation_map_smul F G hF hG hK hd Complex.I v hz ht
  simp only [hi, fderiv_id, ContinuousLinearMap.id_apply]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a) (Φ : ℝ → X → X)
    (h₀ : ∀ x, Φ 0 x = x) (hΦ : ∀ t, Continuous (Φ t))
    (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (e q : Chart n X) z t, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℝ 2 (Function.uncurry (fun s ↦ q.val ∘ Φ s ∘ e.val.symm)) (t, z))
    (e q : Chart n X) {z : V} (t : ℝ) (hz : z ∈ e.val.target)
    (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    ContDiffAt ℂ 2 F z ∧ ∀ v, fderiv ℝ F z (Complex.I • v) = Complex.I • fderiv ℝ F z v := by
  intro F
  have h := hs.positive.differentiableAt_gradient_flow f Φ h₀ hΦ hγ hs.holomorphic hd e q t hz hq
  refine ⟨hs.positive.contDiffAt_gradient_flow f Φ h₀ hΦ hγ hs.holomorphic hd e q t hz hq, ?_⟩
  intro v
  unfold F
  rw [h.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ F z) Complex.I v

assert_no_sorry LeanGeometry.Kahler.gradient_variation_map_smul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.differentiableAt_gradient_flow
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.contDiffAt_gradient_flow
