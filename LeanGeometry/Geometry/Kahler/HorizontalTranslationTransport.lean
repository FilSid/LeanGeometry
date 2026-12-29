module

public import LeanGeometry.Geometry.Kahler.FlowPairing
public import LeanGeometry.Geometry.Kahler.GradientPairing
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue

/-! # Potentials and gradients under translations

A constant gradient pairing gives an affine potential along every
trajectory. A holomorphic isometry translating a real function by a
constant transports its gradient to the gradient at the image point.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- A potential with constant pairing with the generating gradient
changes affinely along the global flow. -/
theorem IsPositiveForm.translate_eq_of_gradientPair (hw : IsPositiveForm w)
    (s : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn s (fun t ↦ Φ t x) univ)
    (s' : FunR) {c : ℝ} (hs' : ∀ x, hw.gradientPair s' s x = c) (t : ℝ) (x : X) :
    s' (Φ t x) = s' x + t * c := by
  have hd (r : ℝ) : HasDerivAt (fun a ↦ s' (Φ a x)) c r := by
    let e := achart V (Φ r x)
    have he : Φ r x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source he
    have h := ((smooth_in_chart s' e hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      r ((hγ x r trivial).2 e he)
    rw [← hw.gradientPair_apply s' s e hz, e.val.left_inv he, hs'] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [(hγ x r trivial).1.eventually (e.val.open_source.eventually_mem he)]
      with a ha
    exact congrArg s' (e.val.left_inv ha).symm
  have hh (r : ℝ) : HasDerivAt (fun a ↦ s' (Φ a x) - a * c) 0 r := by
    have h := (hd r).sub ((hasDerivAt_id' r).mul_const c)
    rw [one_mul, sub_self] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun r ↦ (hh r).differentiableAt)
    (fun r ↦ (hh r).deriv) t 0
  rw [Φ.map_zero_apply, zero_mul, sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

/-- Under a holomorphic isometric flow, the gradient of a translated
potential transforms by the complex differential of each time map. -/
theorem IsPositiveForm.chartGradient_flow_of_translate (hw : IsPositiveForm w)
    (Φ : Flow ℝ X)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun a ↦ q.val ∘ Φ a ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hiso : ∀ t (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
      pullbackPairing w (Φ t) e z u v = w.val e z ![u,v])
    (s' : FunR) {c : ℝ} (hs' : ∀ t x, s' (Φ t x) = s' x + t * c)
    (t : ℝ) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    fderiv ℂ F z (hw.chartGradient s' e z) = hw.chartGradient s' q (F z) := by
  intro F
  let D := fderiv ℂ F z
  have hc : Continuous (Φ t) := Φ.continuous continuous_const continuous_id
  have hF : DifferentiableAt ℂ F z := (hd t e q z hz hq).1.differentiableAt two_ne_zero
  have ht : F z ∈ q.val.target := q.val.map_source hq
  have his (u v : V) :
      w.val q (F z) ![D u, Complex.I • D v] = w.val e z ![u, Complex.I • v] := by
    rw [← hiso t e z hz, pullbackPairing_apply w hc e q hz hq hF]
    rw [map_smul]
  have hD : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    by_contra hn
    have h := hw e z hz v hn
    rw [← his, hv] at h
    change 0 < (w.val q (F z)).curryLeft 0 ![Complex.I • (0 : V)] at h
    rw [map_zero] at h
    exact lt_irrefl _ h
  have hsur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hD
  have he : (s' ∘ q.val.symm) ∘ F =ᶠ[𝓝 z] fun y ↦ (s' ∘ e.val.symm) y + t * c := by
    filter_upwards [(hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)] with y hy
    simp only [F, Function.comp_apply, q.val.left_inv (show Φ t (e.val.symm y) ∈ q.val.source
      from hy), hs']
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((smooth_in_chart s' q ht).differentiableAt (by simp))
    (hF.restrictScalars ℝ), fderiv_add_const, hF.fderiv_restrictScalars ℝ] at hh
  let a := hw.chartGradient s' e z
  let b := hw.chartGradient s' q (F z)
  by_contra hn
  have h := hw q _ ht (D a - b) (sub_ne_zero.mpr hn)
  obtain ⟨v, hv⟩ := hsur (D a - b)
  change 0 < (w.val q (F z)).curryLeft (D a - b) ![Complex.I • (D a - b)] at h
  rw [map_sub, ContinuousAlternatingMap.sub_apply] at h
  change 0 < w.val q (F z) ![D a, Complex.I • (D a - b)] -
    w.val q (F z) ![b, Complex.I • (D a - b)] at h
  rw [← hv, his, hw.chartGradient_pairing s' e hz, hw.chartGradient_pairing s' q ht] at h
  exact (sub_pos.mp h).ne (DFunLike.congr_fun hh v)

end LeanGeometry.Kahler
