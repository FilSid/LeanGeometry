module

public import LeanGeometry.Geometry.Kahler.MatrixFlowTrace
public import LeanGeometry.Geometry.Kahler.MatrixEvolution
import LeanGeometry.Geometry.Kahler.PrimitiveOrder
import LeanGeometry.Analysis.Matrix.JacobiDet
import Mathlib.Tactic.Ring

/-! # Volume variation for a rescaled holomorphic gradient flow

The complex determinant is the real volume factor in fixed coordinates.
Take its real derivative at arbitrary time, keeping the scale independent
of the potential and of the curvature.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set
open scoped ContDiff Manifold ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The logarithmic variation of transported volume is twice the
complex Laplacian at the image point minus the scaling contribution. -/
theorem IsPositiveForm.hasDerivAt_rescaledMetricMatrix_det (hw : IsPositiveForm w)
    (f : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (a : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (t : ℝ) :
    let M := rescaledMetricMatrix w Φ a e z
    HasDerivAt (fun s ↦ (M s).det.re)
      (2 * (preferredTrace w (ddC n X f).val (Φ t (e.val.symm z)) - n * a) * (M t).det.re) t := by
  intro M
  let B := rescaledMetricMatrix (ddC n X f) Φ a e z t
  have hd := hw.hasDerivAt_rescaledMetricMatrix f Φ hγ hreg a e hz t
  have hp : 0 < (M t).det := (hw.posDef_rescaledMetricMatrix Φ
    (fun s u v y hy hx ↦ (hreg s u v y hy hx).1.differentiableAt two_ne_zero) a e hz t).det_pos
  have hi : IsUnit (M t).det := isUnit_iff_ne_zero.mpr hp.ne'
  have he := (hasDerivWithinAt_det (hd.hasDerivWithinAt (s := univ)) hi).hasDerivAt Filter.univ_mem
  have h : HasDerivAt (fun s ↦ (M s).det.re)
      ((M t).det * ((M t)⁻¹ * ((2 : ℝ) • B - (2 * a) • M t)).trace).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t he
  have ht : ((M t)⁻¹ * B).trace.re =
      preferredTrace w (ddC n X f).val (Φ t (e.val.symm z)) :=
    trace_rescaledMetricMatrix w (ddC n X f) Φ a e z t hi
  rw [← ht]
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,(M t).nonsing_inv_mul hi,
    trace_sub,trace_smul,trace_smul,trace_one,Complex.mul_re,← (Complex.pos_iff.mp hp).2] at h
  convert h using 1
  simp only [Fintype.card_fin,Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.natCast_re]
  ring

end LeanGeometry.Kahler
