module

public import LeanGeometry.Bridges.Kahler.PrimitiveNormalized
import Mathlib.Tactic.FinCases

/-! # Testing the vertical density against an affine multiple of a trace

The pullback of an affine function has zero complex Hessian. Using
this as the primitive in the first mixed trace test leaves both
endpoints unchanged, so the vertical trace integral vanishes.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Every affine multiple of a compactly supported base Levi trace has
zero integral against the background vertical density. -/
theorem integral_vertical_affine_trace_eq_zero (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {B : Opens E} (η : 𝓓(B, ℝ)) (hc : IsCompact ((q ∘ u) ⁻¹' tsupport η))
    (f : V(d) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hlin : ∀ y, fderiv ℝ (fderiv ℝ f) y = 0) :
    let π := q ∘ u
    let χ := (η : E → ℝ) ∘ q
    let ψ := fun y ↦ (leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm y))).trace.re
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let W := horizontalMixedDensity w Q w T
    Integrable (fun x ↦ W x * (f (u x) * ψ (π x))) μ(w,hw) ∧
      (∫ x, W x * (f (u x) * ψ (π x)) ∂μ(w,hw)) = 0 := by
  intro π χ ψ Q W
  let p : FunR := ⟨f ∘ u,contMDiff_comp_projection u f hf hu⟩
  have hzero : ddC n X p = 0 := by
    apply closedForm_ext
    intro e z hz
    have hm : metricMatrix (ddC n X p) e z = 0 := by
      rw [metricMatrix_ddC p e hz,show p ∘ e.val.symm = f ∘ (u ∘ e.val.symm) from rfl,
        leviMatrix_comp_complex (hf.of_le (by simp)).contDiffAt ((hu e z hz).of_le (by simp)),
        hlin]
      have h : leviMatrix (0 : V(d) →L[ℝ] V(d) →L[ℝ] ℝ) = 0 := by
        ext i j
        simp [leviMatrix,leviValue]
        rfl
      rw [h,Matrix.mul_zero,Matrix.zero_mul]
    refine ContinuousAlternatingMap.ext fun a ↦ ?_
    rw [show a = ![a 0,a 1] from funext fun i ↦ by fin_cases i <;> rfl,metricMatrix_eval _ e hz,hm]
    simp
  have hp : IsPositiveForm ((1 : ℝ) • w + ddC n X p) := by rwa [one_smul,hzero,add_zero]
  obtain ⟨_,s,_,hi,he⟩ :=
    hw.exists_normalized_transgression σ hd S T hS hT u hu hs η hc one_pos p hp
  simp only [one_pow,inv_one,one_mul,one_smul,hzero,smul_zero,add_zero] at hi he
  exact ⟨hi,(left_eq_add.mp he)⟩

end LeanGeometry.Kahler.IsPositiveForm
