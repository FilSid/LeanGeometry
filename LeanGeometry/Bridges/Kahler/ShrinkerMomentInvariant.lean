module

public import LeanGeometry.Bridges.Kahler.ShrinkerSolitonTorus
import LeanGeometry.Bridges.Kahler.ShrinkerKillingClosureVariation
import Mathlib.Analysis.Calculus.MeanValue

/-! # Invariance of the moment map under the soliton torus

The skew symmetry of the Hamiltonian pairing exchanges the two flows:
if the flow of J∇u preserves f, the flow of J∇f preserves u. Each torus
Hamiltonian therefore stays constant on the rotated soliton trajectories
and hence on their isometric closure.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped ContDiff Manifold Topology

variable {n k : ℕ} {X : Type*}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

namespace IsPositiveForm

variable [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}

/-- Skew symmetry of the derivatives along the rotated gradients. -/
theorem fderiv_rotated_gradient_skew (hw : IsPositiveForm w) (f u : FunR)
    (q : Chart n X) {z : V} (hz : z ∈ q.val.target) :
    fderiv ℝ (u ∘ q.val.symm) z (Complex.I • hw.chartGradient f q z) =
      -fderiv ℝ (f ∘ q.val.symm) z (Complex.I • hw.chartGradient u q z) := by
  obtain ⟨A, hA, ha⟩ := (w.property.2.1 q z hz).2.2
  rw [← hw.chartGradient_pairing u q hz, ← hw.chartGradient_pairing f q hz,
    smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_one_smul, ha, ha,
    Matrix.mulVec_neg, Matrix.mulVec_neg, dotProduct_neg, dotProduct_neg, Complex.neg_im,
    Complex.neg_im, ← star_hermitian_pairing hA, Complex.star_def, Complex.conj_im, mul_neg]

/-- If the rotated flow of u preserves f, the rotated flow of f preserves u. -/
theorem invariant_of_rotated_gradient_flow (hw : IsPositiveForm w) (f u : FunR)
    (Φ Ψ : Flow ℝ X) (hΦ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΨ : ∀ x, hw.IsRotatedGradientCurveOn u (fun t ↦ Ψ t x) univ)
    (hf : ∀ t x, f (Ψ t x) = f x) (t : ℝ) (x : X) :
    u (Φ t x) = u x := by
  have hzero := fderiv_eq_zero_of_invariant_flow f Ψ hf
    (fun q z ↦ Complex.I • hw.chartGradient u q z) (fun y r ↦ (hΨ y r trivial).2)
  have hd (r : ℝ) : HasDerivAt (fun s ↦ u (Φ s x)) 0 r := by
    let q := achart V (Φ r x)
    have hx : Φ r x ∈ q.val.source := mem_chart_source _ _
    have hz := q.val.map_source hx
    have hu := (smooth_in_chart u q hz).differentiableAt (by simp)
    obtain ⟨hc, hv⟩ := hΦ x r trivial
    have h := hu.hasFDerivAt.comp_hasDerivAt r (hv q hx)
    rw [hw.fderiv_rotated_gradient_skew f u q hz, hzero q _ hz, neg_zero] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hc.eventually (q.val.open_source.eventually_mem hx)] with s hs
    simp only [Function.comp_apply, q.val.left_inv hs]
  simpa only [Φ.map_zero_apply] using
    is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t 0

end IsPositiveForm

variable [EMetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {Φ : Flow ℝ X} {hi : ∀ t, Isometry (Φ t)}
    {e : isometricFlowClosure Φ hi ≃ₜ* (Fin k → Circle)}
    {μ : X → (Fin k → ℝ) →L[ℝ] ℝ}

/-- The moment map is invariant under the entire soliton torus. -/
theorem IsKahlerRicciShrinker.IsTorusMoment.moment_invariant
    {hs : IsKahlerRicciShrinker w f a} (h : hs.IsTorusMoment e μ)
    (hγ : ∀ x, hs.positive.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (g : isometricFlowClosure Φ hi) (x : X) : μ (g • x) = μ x := by
  ext ξ
  obtain ⟨u, hu, hvel, -⟩ := h.component ξ
  rw [hu, hu]
  let Ψ := torusFlow X e ξ
  have hΨ (y : X) : hs.positive.IsRotatedGradientCurveOn u (fun t ↦ Ψ t y) univ := by
    intro r _
    refine ⟨(Ψ.continuous continuous_id continuous_const).continuousAt, fun q hq ↦ ?_⟩
    rw [← hvel q _ (q.val.map_source hq)]
    exact (torusGenerator_spec e h.holomorphic ξ).2.2 y r q hq
  have hf (t : ℝ) (y : X) : f (Ψ t y) = f y := h.potential_invariant _ y
  exact isometricFlowClosure.invariant Φ hi u.contMDiff.continuous
    (hs.positive.invariant_of_rotated_gradient_flow f u Φ Ψ hγ hΨ hf) g x

end LeanGeometry.Kahler
