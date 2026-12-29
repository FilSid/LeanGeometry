module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import LeanGeometry.Geometry.Kahler.HorizontalRadial
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Complex coordinate expression for a raised Levi form -/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix
open scoped Manifold ContDiff RealInnerProductSpace

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- The raised Levi form of half the squared norm of a holomorphic map is the
sum of its coordinate differentials multiplied by the gradients of the real
parts. At regular points of a Riemannian submersion these gradients lift the
coordinate vectors. The formula also holds at critical points. -/
theorem IsPositiveForm.raised_eq_sum_of_holomorphic_coordinates (hw : IsPositiveForm w)
    (p : FunR) (s : Fin d → FunR) (Z : X → V(d))
    (hnorm : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hZ : ∀ x i, (Z x i).re = s i x)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (v : V(n)) :
    ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v =
      ∑ i, fderiv ℂ (Z ∘ e.val.symm) z v i • hw.chartGradient (s i) e z := by
  let D := fderiv ℂ (Z ∘ e.val.symm) z
  let Q := euclideanModelEquiv d
  let F := Q ∘ (Z ∘ e.val.symm) ∘ S
  have hy : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hd := ((hhol e z hz).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have hF (u : V(n)) : fderiv ℝ F (T z) (T u) = Q (D u) := by
    have hd' : HasFDerivAt (Z ∘ e.val.symm) (D.restrictScalars ℝ) (S (T z)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hd
    rw [(Q.hasFDerivAt.comp (T z) (hd'.comp (T z) (S).hasFDerivAt)).fderiv]
    change Q (D (S (T u))) = Q (D u)
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hpair (i : Fin d) (c : ℂ) (u : V(n)) :
      chartRealMetric w e (T z) (T (c • hw.chartGradient (s i) e z)) (T u) =
        (star c * D u i).re := by
    let R : V(d) →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.proj i)
    have he : s i ∘ e.val.symm = R ∘ (Z ∘ e.val.symm) := funext fun _ ↦ (hZ _ i).symm
    have hm (x y : V(n)) : w.val e z ![c • x, I • y] = w.val e z ![x, I • (star c • y)] := by
      simp only [metricMatrix_eval w e hz, star_smul, smul_dotProduct, mulVec_smul,
        dotProduct_smul]
    simp only [chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hm, hw.chartGradient_pairing (s i) e hz, he, (R.hasFDerivAt.comp z hd).fderiv]
    change (D (star c • u) i).re = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  apply (T).injective
  apply (hw.chartRealMetric_invertible e hy).injective
  refine ContinuousLinearMap.ext fun y ↦ ?_
  obtain ⟨u, rfl⟩ := (T).surjective y
  have hl := hw.chartRealMetric_raised (ddC n X p) e hy (T v) (T u)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hl
  have hr := chartRealMetric_ddC_half_sum_norm_sq Z hhol p hnorm e hy (T v) (T u)
  change chartRealMetric (ddC n X p) e (T z) (T v) (T u) =
    ⟪fderiv ℝ F (T z) (T v), fderiv ℝ F (T z) (T u)⟫ at hr
  rw [hF, hF, PiLp.inner_apply] at hr
  change chartRealMetric w e (T z) (T _) (T u) = _
  rw [hl, hr, map_sum, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪D v i, D u i⟫ = _
  rw [Complex.inner, mul_comm (D u i), ← Complex.star_def]
  exact (hpair i (D v i) u).symm

end LeanGeometry.Kahler
