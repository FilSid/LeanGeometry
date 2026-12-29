module

public import LeanGeometry.Bridges.Kahler.DriftEigenfunction
import LeanGeometry.Geometry.Complex.LogJacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Weighted energy of homogeneous holomorphic coordinates -/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
private theorem contMDiff_re_of_holomorphic {h : X → ℂ}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun x ↦ (h x).re) := by
  intro x
  rw [contMDiffAt_iff_source]
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hs : ContDiffAt ℝ ∞ (h ∘ e.val.symm) (e.val x) :=
    ((hh e _ hz).restrict_scalars ℝ).of_le (by simp)
  exact (Complex.reCLM.contDiff.contDiffAt.comp _ hs).contMDiffAt.contMDiffWithinAt

/-- The real part of a homogeneous holomorphic function has opposite
eigenvalues for gradient differentiation and the weighted Laplacian. -/
theorem IsPositiveForm.driftLaplacian_re_eq_neg_mul (hw : IsPositiveForm w) (f u : FunR)
    {h : X → ℂ} {rate : ℝ} (hu : ∀ x, u x = (h x).re)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (rate : ℂ) * h (e.val.symm z)) :
    (∀ x, hw.gradientPair f u x = rate * u x) ∧
    (∀ x, hw.driftLaplacian f u x = -rate * u x) := by
  have he (e : Chart n X) : u ∘ e.val.symm = fun z ↦ (h (e.val.symm z)).re :=
    funext fun z ↦ hu (e.val.symm z)
  have hG (x : X) : hw.gradientPair f u x = rate * u x := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have hd := ((hh e _ hz).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have hr := (Complex.reCLM.hasFDerivAt.comp (e.val x) hd).fderiv
    rw [hw.gradientPair_comm f u]
    change fderiv ℝ (u ∘ e.val.symm) (e.val x) (hw.chartGradient f e (e.val x)) = _
    rw [he, show (fun z ↦ (h (e.val.symm z)).re) = Complex.reCLM ∘ (h ∘ e.val.symm) from rfl,
      hr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      hRate e _ hz, e.val.left_inv hx, hu]
    simp [Complex.mul_re]
  refine ⟨hG, fun x ↦ ?_⟩
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hddc : (ddC n X u).val e (e.val x) = 0 := by
    rw [ddC_apply u e hz, he]
    exact extDeriv_dC_re_zero ((hh e _ hz).of_le (by simp))
  have hmat : metricMatrix (ddC n X u) e (e.val x) = 0 := by
    apply metricMatrix_eq_of_eval
    intro a b
    simp [hddc]
  unfold IsPositiveForm.driftLaplacian
  change 2 * ((metricMatrix w e (e.val x))⁻¹ *
    metricMatrix (ddC n X u) e (e.val x)).trace.re - hw.gradientPair f u x = _
  rw [hmat, Matrix.mul_zero, trace_zero, zero_re, mul_zero, zero_sub, hG, neg_mul]

/-- The real and imaginary parts of a homogeneous holomorphic function
are smooth drift eigenfunctions with the common real weight. -/
theorem IsPositiveForm.exists_holomorphic_drift_eigenfunction_components
    (hw : IsPositiveForm w) (f : FunR) (h : X → ℂ) {rate : ℝ}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (rate : ℂ) * h (e.val.symm z)) :
    ∃ u v : FunR, (∀ x, u x = (h x).re) ∧ (∀ x, v x = (h x).im) ∧
      ((∀ x, hw.gradientPair f u x = rate * u x) ∧
        (∀ x, hw.driftLaplacian f u x = -rate * u x)) ∧
      ((∀ x, hw.gradientPair f v x = rate * v x) ∧
        (∀ x, hw.driftLaplacian f v x = -rate * v x)) := by
  let g : X → ℂ := fun x ↦ -I * h x
  have hg (e : Chart n X) z (hz : z ∈ e.val.target) : ContDiffAt ℂ ω (g ∘ e.val.symm) z :=
    contDiffAt_const.mul (hh e z hz)
  have hgRate (e : Chart n X) z (hz : z ∈ e.val.target) :
      fderiv ℂ (g ∘ e.val.symm) z (hw.chartGradient f e z) = (rate : ℂ) * g (e.val.symm z) := by
    have H := ((hh e z hz).differentiableAt (by simp)).hasFDerivAt.const_mul (-I)
    change HasFDerivAt (g ∘ e.val.symm) _ z at H
    rw [H.fderiv, _root_.smul_apply, smul_eq_mul, hRate e z hz]
    exact mul_left_comm _ _ _
  let u : FunR := ⟨fun x ↦ (h x).re, contMDiff_re_of_holomorphic hh⟩
  let v : FunR := ⟨fun x ↦ (g x).re, contMDiff_re_of_holomorphic hg⟩
  refine ⟨u, v, fun _ ↦ rfl, fun x ↦ ?_, ?_⟩
  · change (-I * h x).re = (h x).im
    simp [Complex.mul_re]
  · obtain ⟨huG, huL⟩ := hw.driftLaplacian_re_eq_neg_mul f u (fun _ ↦ rfl) hh hRate
    obtain ⟨hvG, hvL⟩ := hw.driftLaplacian_re_eq_neg_mul f v (fun _ ↦ rfl) hg hgRate
    exact ⟨⟨huG, huL⟩, ⟨hvG, hvL⟩⟩

/-- The real and imaginary parts of a holomorphic function homogeneous along
the gradient of f have finite weighted square mass, first moment and Dirichlet
energy. Both components use the original volume with weight exp(−f). -/
theorem IsPositiveForm.exists_integrable_components_of_holomorphic_drift_eigenfunction
    [T2Space X] [SigmaCompactSpace X] (hw : IsPositiveForm w) (f : FunR) (h : X → ℂ)
    (hf : ∀ t, IsCompact {x | f x ≤ t}) {c d rate : ℝ} (hd : 0 < d)
    (hLf : ∀ x, hw.driftLaplacian f f x = c - d * f x)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (rate : ℂ) * h (e.val.symm z)) :
    ∃ u v : FunR, (∀ x, u x = (h x).re) ∧ (∀ x, v x = (h x).im) ∧
      let estimate (p : FunR) :=
        Integrable (fun x ↦ p x ^ 2) (hw.weightedVolume f) ∧
        Integrable (fun x ↦ f x * p x ^ 2) (hw.weightedVolume f) ∧
        d * (∫ x, f x * p x ^ 2 ∂(hw.weightedVolume f)) ≤
          (c + 2 * rate) * (∫ x, p x ^ 2 ∂(hw.weightedVolume f)) ∧
        Integrable (hw.gradientSq p) (hw.weightedVolume f) ∧
        (∫ x, hw.gradientSq p x ∂(hw.weightedVolume f)) =
          rate * (∫ x, p x ^ 2 ∂(hw.weightedVolume f))
      estimate u ∧ estimate v := by
  obtain ⟨u, v, hu, hv, ⟨huG, huL⟩, ⟨hvG, hvL⟩⟩ :=
    hw.exists_holomorphic_drift_eigenfunction_components f h hh hRate
  exact ⟨u, v, hu, hv,
    hw.integrable_sq_and_gradientSq_of_drift_eigenfunction f f u hf hd hLf huG huL,
    hw.integrable_sq_and_gradientSq_of_drift_eigenfunction f f v hf hd hLf hvG hvL⟩

end LeanGeometry.Kahler
