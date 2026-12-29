module

public import LeanGeometry.Bridges.Kahler.PrimitiveVolumeWeight
public import LeanGeometry.Geometry.Kahler.ScalarTransport
import LeanGeometry.Geometry.Kahler.PrimitiveOrder
import LeanGeometry.Geometry.Kahler.PrimitiveHessian
import Mathlib.Tactic.Ring

/-! # Global volume of a rescaled gradient-flow metric

The scalar transport is precisely the density of the normalized
finite-time Riemannian volume, with any proposed fiber dimension.
The metric identity fixes the normalization before the pushforward.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter Set
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

/-- A complete regular gradient flow solving the Ricci potential equation
has normalized volume given by scalar transport at every real time. -/
theorem IsPositiveForm.volume_eq_scalarTransport_of_primitive (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (b s : ℝ) (p : FunR) (hp : ∀ x, p x = 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (r : ℕ) :
    letI : MeasurableSpace X := borel X
    let A := exp (-2 * a * s) • w + ddC n X p
    (∀ (e : Chart n X) z, z ∈ e.val.target → metricMatrix A e z =
      rescaledMetricMatrix w Φ a e z s) ∧
    ∃ hA : IsPositiveForm A, ENNReal.ofReal (exp (2 * a * r * s)) • μ(A,hA) =
      μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) s x)) := by
  intro A
  let : MeasurableSpace X := borel X
  have hm (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      metricMatrix A e z = rescaledMetricMatrix w Φ a e z s := by
    refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
    rw [← (rescaledMetricMatrix_eval w Φ a e z s).2,
      (hw.rescaled_pullback_eq f Φ hγ hreg a b s e hz).2]
    change exp (-2 * a * s) * w.val e z ![u,v] + (ddC n X p).val e z ![u,v] = _
    rw [ddC_apply _ e hz,funext hp]
  have hA : IsPositiveForm A := by
    intro e z hz
    apply (positive_iff_posDef (metricMatrix_isHermitian A e hz) (metricMatrix_eval A e hz)).mpr
    rw [hm e z hz]
    exact hw.posDef_rescaledMetricMatrix Φ
      (fun t j q v hv hq ↦ (hreg t j q v hv hq).1.differentiableAt two_ne_zero) a e hz s
  refine ⟨hm,hA,?_⟩
  obtain ⟨_,_,_,_,_,hρ⟩ := hw.scalarTransport_spec he Φ hγ hreg r
  have hscale : exp (2 * a * r * s) = (exp (-2 * a * s) ^ r)⁻¹ := by
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    ring
  rw [← hw.withDensity_mixed_const hA (Real.exp_pos _).le,hscale]
  congr 1
  funext x
  let e := achart V x
  let z := e.val x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hx
  have h := hρ e z hz s
  rw [show e.val.symm z = x from e.val.left_inv hx] at h
  rw [mixedDensity_apply,mixedDet_const]
  change ENNReal.ofReal ((exp (-2 * a * s) ^ r)⁻¹ *
    ((metricMatrix A e z).det.re / (metricMatrix w e z).det.re)) = _
  rw [hm e z hz,← mul_div_assoc,h,mul_div_cancel_right₀ _ (hw.det_pos e hz).ne']

end LeanGeometry.Kahler
