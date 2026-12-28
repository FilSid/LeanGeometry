module

public import LeanGeometry.Bridges.Kahler.MixedVolume
public import LeanGeometry.Geometry.Kahler.MixedSupport
import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.Tactic.Ring

/-! # Integration by parts with one repeated background form

There are two metrics here. The test is written against the volume of
one, while the other occurs in the repeated slots. Change the reference
measure to the repeated metric, identify the single Hessian slot with
the trace, and use the divergence theorem for that same metric.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    {w b : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

/-- One variable slot in a mixed top power of a metric of complex
dimension `n+1` gives the form trace divided by `n+1`. -/
theorem mixedDensity_one_slot (hw : IsPositiveForm w) (a : ↥(closedForms (n + 1) X)) (x : X) :
    let e := achart V x
    let z := e.val x
    ((n + 1 : ℕ) : ℝ) * mixedDensity w (Fin.cons a (fun _ ↦ w)) x =
      ((metricMatrix w e z)⁻¹ * metricMatrix a e z).trace.re := by
  intro e z
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  let G := metricMatrix w e z
  let A := metricMatrix a e z
  have hG : (G.det.re : ℂ) = G.det :=
    Complex.ext (Complex.ofReal_re _) (Complex.pos_iff.mp (hw.posDef e hz).det_pos).2
  have h := congrArg Complex.re (mixedDet_one_slot 0 A G (hw.posDef e hz).det_pos.ne')
  rw [← hG, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  let F : Fin (n + 1) → ↥(closedForms (n + 1) X) := Fin.cons a (fun _ ↦ w)
  have he : (fun i ↦ metricMatrix (F i) e z) = (fun i ↦ if i = 0 then A else G) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [F, G, A]
  change ((n + 1 : ℕ) : ℝ) * ((mixedDet (fun i ↦ metricMatrix (F i) e z)).re / G.det.re) = _
  rw [he, ← mul_div_assoc, h, mul_div_cancel_right₀ _ (hw.det_pos e hz).ne']

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
variable [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]

private theorem integral_diagonal_add_gradient (hw : IsPositiveForm w) (t p : FunR)
    (ht : HasCompactSupport t) :
    2 * ((n + 1 : ℕ) : ℝ) *
      (∫ x, t x * mixedDensity w (Fin.cons (ddC _ X p) (fun _ ↦ w)) x ∂μ(w,hw)) +
      (∫ x, hw.gradientPair t p x ∂μ(w,hw)) = 0 := by
  have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hm := hw.integrable_mul_mixedDensity_ddC (μ := μ(w,hw)) (fun _ ↦ w) t p (.inl ht)
  have hg : Integrable (hw.gradientPair t p) μ(w,hw) :=
    (hw.gradientPair_continuous t p).integrable_of_hasCompactSupport
      (hw.gradientPair_hasCompactSupport t p ht)
  rw [← integral_const_mul, ← integral_add (hm.const_mul _) hg]
  refine Eq.trans (integral_congr_ae ?_) (hw.integral_scaledGradient_divergence t p ht)
  filter_upwards with x
  dsimp only
  rw [← hw.mixedDensity_one_slot (ddC _ X p) x]
  ring

/-- Symmetry with respect to two compact tests for an arbitrary
repeated positive background, including dimension one. -/
theorem integral_mixedDensity_diagonal (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (t p : FunR) (ht : HasCompactSupport t) (hp : HasCompactSupport p) :
    (∫ x, t x * mixedDensity w (Fin.cons (ddC _ X p) (fun _ ↦ b)) x ∂μ(w,hw)) =
      ∫ x, p x * mixedDensity w (Fin.cons (ddC _ X t) (fun _ ↦ b)) x ∂μ(w,hw) := by
  rw [hw.integral_mixedDensity_independent hb, hw.integral_mixedDensity_independent hb]
  have h₁ := hb.integral_diagonal_add_gradient t p ht
  have h₂ := hb.integral_diagonal_add_gradient p t hp
  simp_rw [hb.gradientPair_comm p t] at h₂
  exact mul_left_cancel₀ (by positivity : 2 * ((n + 1 : ℕ) : ℝ) ≠ 0)
    (add_right_cancel (h₁.trans h₂.symm))

end LeanGeometry.Kahler.IsPositiveForm
