module

public import LeanGeometry.Geometry.Kahler.CanonicalDensity
public import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rotation invariance of the density of a pluricanonical eigenform

For a weight λ and a coefficient τ of a section of K^m the infinitesimal
weight identity is Dτ(A) + m tr(DA) τ = λτ. Along iA the λ term has
zero real part. The remaining term cancels the volume Jacobian.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Filter Complex
open scoped Manifold ContDiff Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

private theorem log_norm_derivative {τ : V → ℂ} {z : V}
    (ht : DifferentiableAt ℂ τ z) (hn : τ z ≠ 0) (v : V) {w : ℂ}
    (he : fderiv ℂ τ z v = w * τ z) :
    fderiv ℝ (fun y ↦ Real.log (normSq (τ y))) z v = 2 * w.re := by
  have hp : ‖τ z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  have hd := (ht.hasFDerivAt.restrictScalars ℝ).norm_sq.log hp
  simp only [Complex.normSq_eq_norm_sq]
  rw [hd.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, he, nsmul_eq_mul]
  rw [real_inner_eq_re_inner ℂ, show w * τ z = w • τ z from rfl, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp
  field_simp
  ring_nf
  rw [← Complex.ofReal_pow, ofReal_re, ofReal_im]
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The imaginary part of the infinitesimal frame identity gives exactly
the logarithmic derivative required for the invariant potential. -/
theorem IsPositiveForm.rotated_density_of_eigenform (hw : IsPositiveForm w) (f : FunR)
    (Ω : PositiveVolume n X) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {m : ℕ} (hm : 0 < m) {r : ℝ} {τ : V → ℂ}
    (ht : DifferentiableAt ℂ τ z) (hn : τ z ≠ 0)
    (hΩ : ∀ y ∈ e.val.target, Real.log (Ω.density e y) = Real.log (normSq (τ y)) / (m : ℝ))
    (he : let A := hw.chartGradient f e
          fderiv ℂ τ z (A z) + m * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace * τ z =
            r * τ z) :
    let A := hw.chartGradient f e
    fderiv ℝ (fun y ↦ Real.log (Ω.density e y)) z (I • A z) =
      2 * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace.im := by
  intro A
  let D := (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace
  have ht' : fderiv ℂ τ z (A z) + m * D * τ z = r * τ z := he
  have he' : fderiv ℂ τ z (I • A z) = (I * (r - m * D)) * τ z := by
    rw [map_smul, smul_eq_mul, eq_sub_of_add_eq ht']
    ring
  have hg : (fun y ↦ Real.log (Ω.density e y)) =ᶠ[𝓝 z]
      (fun y ↦ Real.log (normSq (τ y)) / (m : ℝ)) :=
    (e.val.open_target.eventually_mem hz).mono hΩ
  have hfun : (fun y ↦ Real.log (normSq (τ y)) / (m : ℝ)) =
      (m : ℝ)⁻¹ • (fun y ↦ Real.log (normSq (τ y))) := by
    funext y
    exact div_eq_inv_mul _ _
  rw [hg.fderiv_eq, hfun, fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply]
  simp only [smul_eq_mul, log_norm_derivative ht hn _ he', I_mul_re, sub_im, ofReal_im,
    mul_im, natCast_im, natCast_re, zero_mul, add_zero, zero_sub, neg_neg]
  have h : (m : ℝ) ≠ 0 := by positivity
  unfold D
  field_simp

end LeanGeometry.Kahler
