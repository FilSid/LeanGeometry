module

public import LeanGeometry.Bridges.Kahler.PrimitiveAffine
import LeanGeometry.Geometry.Kahler.PrimitiveLinearTest
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Vanishing first derivatives of the vertical pushforward

Apply the affine trace identity twice, with the given test and with
that test multiplied by a linear function. The trace product rule
isolates the desired base derivative.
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

/-- The background vertical measure annihilates the pullback of every
directional derivative of a compactly supported test in the base. -/
theorem integral_vertical_derivative_eq_zero (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {B : Opens E} (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K))
    (v : E) (η : 𝓓(B, ℝ)) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let W := horizontalMixedDensity w Q w T
    (∫ x, W x * fderiv ℝ η (π x) v ∂μ(w,hw)) = 0 := by
  intro π Q W
  obtain ⟨f,hf⟩ := exists_levi_trace_product ((euclideanModelEquiv d).symm v)
  let χ := (η : E → ℝ) ∘ q
  let ρ : 𝓓(B, ℝ) := ⟨fun y ↦ f ((euclideanModelEquiv d).symm y) * η y,
    (f.contDiff.comp (euclideanModelEquiv d).symm.contDiff).mul η.contDiff,
    η.hasCompactSupport.mul_left,tsupport_mul_subset_right.trans η.tsupport_subset⟩
  let ψ := fun (τ : 𝓓(B, ℝ)) y ↦
    (leviMatrix (fderiv ℝ (fderiv ℝ ((τ : E → ℝ) ∘ q)) ((euclideanModelEquiv d).symm y))).trace.re
  have hχ : ContDiff ℝ 2 χ := (η.contDiff.of_le (by simp)).comp (euclideanModelEquiv d).contDiff
  have he (x : X) : ψ ρ (π x) =
      f (u x) * ψ η (π x) + fderiv ℝ η (π x) v / 2 := by
    have h : (ρ : E → ℝ) ∘ q = fun y ↦ f y * χ y := by
      funext y
      change f ((euclideanModelEquiv d).symm (q y)) * χ y = _
      rw [(euclideanModelEquiv d).symm_apply_apply]
    simp only [ψ,π,h,Function.comp_apply,(euclideanModelEquiv d).symm_apply_apply]
    rw [hf _ hχ]
    unfold χ
    rw [(euclideanModelEquiv d).comp_right_fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,(euclideanModelEquiv d).apply_symm_apply]
  obtain ⟨hi,hi'⟩ := hw.integral_vertical_affine_trace_eq_zero σ hd S T hS hT u hu hs η
    (hproper _ η.hasCompactSupport η.tsupport_subset) f f.contDiff (by
      rw [show fderiv ℝ (⇑f) = (fun _ ↦ f) from funext fun _ ↦ f.hasFDerivAt.fderiv]
      simp)
  obtain ⟨hj,hj'⟩ := hw.integral_vertical_affine_trace_eq_zero σ hd S T hS hT u hu hs ρ
    (hproper _ ρ.hasCompactSupport ρ.tsupport_subset) (fun _ ↦ 1) contDiff_const (by
      rw [show fderiv ℝ (fun _ : V(d) ↦ (1 : ℝ)) = (fun _ ↦ 0) from
        funext fun x ↦ (hasFDerivAt_const (1 : ℝ) x).fderiv]
      simp)
  have h (x : X) : W x * fderiv ℝ η (π x) v =
      2 * (W x * (1 * ψ ρ (π x)) - W x * (f (u x) * ψ η (π x))) := by
    rw [he]
    ring
  simp only [h]
  rw [integral_const_mul,integral_sub hj hi,hj',hi',sub_zero,mul_zero]

end LeanGeometry.Kahler.IsPositiveForm
