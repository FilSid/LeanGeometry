module

public import LeanGeometry.Geometry.Kahler.GradientPairing
import LeanGeometry.Geometry.Kahler.ConeNormalization
import LeanGeometry.Geometry.Kahler.GradientTest
import LeanGeometry.Geometry.Kahler.Hamilton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Constant drift of the difference of two potentials

On the regular locus in Xu–Zhang §4 we use the Hamilton identity to
compute Δ_f f before any shift of f. Cartan's formula gives the other
drift equation from an invariant Kähler potential. Their difference
is constant without a choice of volume character or flow.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Complex Matrix
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The weighted real Laplacian Δ_f p = Δp − ⟨∇f, ∇p⟩. The factor of
two converts the complex trace to the real Riemannian trace. -/
@[expose] noncomputable def driftLaplacian (hw : IsPositiveForm w) (f p : FunR) (x : X) : ℝ :=
  let e := achart V x
  let z := e.val x
  2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re -
    hw.gradientPair f p x

/-- The same drift formula in any chart containing the point. -/
theorem driftLaplacian_apply (hw : IsPositiveForm w) (f p : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.driftLaplacian f p (e.val.symm z) =
      2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re -
        hw.gradientPair f p (e.val.symm z) := by
  let q := achart V (e.val.symm z)
  have hq : e.val.symm z ∈ q.val.source := mem_chart_source _ _
  let J := LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap
  have hJ : IsUnit J.det := by
    have h := (hw.posDef e hz).det_pos.ne'
    rw [metricMatrix_change w e q hz hq, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  have hJ' : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hJ.star
  rw [metricMatrix_change w e q hz hq, metricMatrix_change (ddC n X p) e q hz hq]
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left Jᴴ _ hJ', ← Matrix.mul_assoc _ _ J,
    ← Matrix.mul_assoc, trace_mul_cycle, J.mul_nonsing_inv hJ, Matrix.one_mul]
  rfl

theorem driftLaplacian_sub (hw : IsPositiveForm w) (f p q : FunR) (x : X) :
    hw.driftLaplacian f (p - q) x = hw.driftLaplacian f p x - hw.driftLaplacian f q x := by
  have h (e : Chart n X) (z : V) : metricMatrix (ddC n X (p - q)) e z =
      metricMatrix (ddC n X p) e z - metricMatrix (ddC n X q) e z := by
    rw [eq_sub_iff_add_eq, ← metricMatrix_add, ← map_add,
      show p - q + q = p from sub_add_cancel p q]
  have hg : hw.gradientPair f (p - q) x = hw.gradientPair f p x - hw.gradientPair f q x := by
    rw [hw.gradientPair_comm f, hw.gradientPair_sub_left, hw.gradientPair_comm p,
      hw.gradientPair_comm q]
  simp only [driftLaplacian, h, Matrix.mul_sub, trace_sub, sub_re, hg]
  ring

/-- The normalized soliton equation gives Δ_f f = κ − 2 f for a real
constant κ, by Hamilton's identity. -/
theorem exists_driftLaplacian_self [PreconnectedSpace X] (hw : IsPositiveForm w)
    {f : FunR} (hs : hw.ricci + ddC n X f = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    ∃ κ : ℝ, ∀ x, hw.driftLaplacian f f x = κ - 2 * f x := by
  have hs' : hw.ricci + ddC n X f = (1 : ℝ) • w := by rw [one_smul, hs]
  obtain ⟨b, hb⟩ := hw.hamilton_identity hs' ha
  refine ⟨2 * n - b, fun x ↦ ?_⟩
  let e := achart V x
  let z := e.val x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hi : IsUnit (metricMatrix w e z).det :=
    isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  have ht := congrArg (fun a : ↥(closedForms n X) ↦
    ((metricMatrix w e z)⁻¹ * metricMatrix a e z).trace.re) hs
  rw [metricMatrix_add, Matrix.mul_add, trace_add, add_re, Matrix.nonsing_inv_mul _ hi,
    trace_one, Fintype.card_fin, Complex.natCast_re] at ht
  have hl := hw.driftLaplacian_apply f f e hz
  have hr := hw.scalar_apply e hz
  rw [e.val.left_inv hx, hw.gradientPair_self] at hl
  rw [e.val.left_inv hx] at hr
  linarith only [hb x, ht, hl, hr]

/-- The drift of a global Kähler potential is determined by its derivative
along the soliton gradient. -/
theorem driftLaplacian_of_potential (hw : IsPositiveForm w) (f : FunR) {φ : FunR}
    (hp : ddC n X φ = w) (x : X) :
    hw.driftLaplacian f φ x = 2 * n - hw.gradientPair φ f x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hi := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  have hl := hw.driftLaplacian_apply f φ e hz
  rw [e.val.left_inv hx, hp, Matrix.nonsing_inv_mul _ hi, trace_one, Fintype.card_fin,
    Complex.natCast_re, hw.gradientPair_comm] at hl
  exact hl

/-- A single additive normalization of f, and a constant drift for the
original difference φ − f, with no hypotheses on a flow or a measure. -/
theorem exists_const_driftLaplacian [PreconnectedSpace X] (hw : IsPositiveForm w)
    {f φ : FunR} (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (I • hw.chartGradient f e z) = 0) :
    ∃ c d : ℝ, (∀ x, hw.gradientPair φ f x = 2 * (c + f x)) ∧
      (∀ x, hw.driftLaplacian f (φ - f) x = d) := by
  obtain ⟨κ, hk⟩ := hw.exists_driftLaplacian_self hs ha
  obtain ⟨c, hc⟩ := hw.exists_add_const_of_invariant_potential f φ hp
    (fun e z hz ↦ (ha e z hz).differentiableAt (by simp)) hi
  have h (x : X) : hw.gradientPair φ f x = 2 * (c + f x) := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    obtain ⟨hgrad, he⟩ := hc.2 e _ (e.val.map_source hx)
    rw [hgrad, e.val.left_inv hx] at he
    exact he
  refine ⟨c, 2 * n - 2 * c - κ, h, fun x ↦ ?_⟩
  rw [hw.driftLaplacian_sub, hw.driftLaplacian_of_potential f hp, h, hk]
  ring

end LeanGeometry.Kahler.IsPositiveForm
