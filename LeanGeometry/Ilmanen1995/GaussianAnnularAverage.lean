module

public import LeanGeometry.Ilmanen1995.GaussianCylinder
public import LeanGeometry.Ilmanen1995.UniformCurvature

/-! # Gaussian input to annular curvature averaging -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

/-- The material energy of the open ball and its time average are
computed against the same slice measure. From the integrated localized
Gaussian inequality one obtains the mass and defect bounds required by
annular curvature averaging. The annular spatial inequality and
integrability of the local curvature energies remain explicit inputs. -/
public theorem average_curvature_le_of_localized_cutoffs_and_annular_slice
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Kernel ℝ P) [IsSFiniteKernel μ]
    (X H N : ℝ × P → E) (hX : Measurable X) (hH : Measurable H) (hN : Measurable N)
    (y : E) {r t D g : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (hD : 0 ≤ D)
    (hNormal : ∀ z, ‖N z‖ ≤ ‖X z - y‖)
    (hInitial : ∀ q > 0, μ 0 {p | ‖X (0, p) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (A₂ : ℝ × P → ℝ) :
    let Φ (τ s : ℝ) (p : P) := ENNReal.ofReal (Huisken1990.backwardGaussian 2 τ (X (s, p) - y) s)
    let W (τ s : ℝ) (p : P) := gaussianDefectIntegrand τ s (X (s, p) - y) (H (s, p)) (N (s, p))
    let d (s : ℝ) (p : P) := ‖X (s, p) - y‖ ^ 2 + 4 * s
    let B (s : ℝ) (q : ℝ) := {p | ‖X (s, p) - y‖ < q}
    let A (s : ℝ) := ∫ p in B s r, A₂ (s, p) ∂(μ s)
    let H₂ (s : ℝ) := ∫ p in B s (2 * r), ‖H (s, p)‖ ^ 2 ∂(μ s)
    (∀ u ∈ Icc (0 : ℝ) t, ∀ τ > u, ∀ j,
      (∫⁻ p, Φ τ u p * expandingParabolicCutoff j (d u p) ∂(μ u)) +
        (∫⁻ s in Ioc 0 u, ∫⁻ p, ENNReal.ofReal (W τ s p) * expandingParabolicCutoff j (d s p) ∂(μ s)) ≤
      ∫⁻ p, Φ τ 0 p * expandingParabolicCutoff j (d 0 p) ∂(μ 0)) →
    IntervalIntegrable A volume (t - r ^ 2) t →
    (∀ s ∈ Icc (t - r ^ 2) t, IntegrableOn (fun p ↦ ‖H (s, p)‖ ^ 2) (B s (2 * r)) (μ s)) →
    IntervalIntegrable H₂ volume (t - r ^ 2) t →
    (∀ s ∈ Icc (t - r ^ 2) t,
      A s ≤ H₂ s + 8 * Real.pi * g + 24 * (r ^ 2)⁻¹ * (μ s).real (B s (2 * r))) →
    (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s) ≤
      8 * Real.pi * g + integralCurvatureConstant * D := by
  intro Φ W d B A H₂ hCut hA hHi hHt hSlice
  obtain ⟨hMass, hWi, hWt, hG⟩ := gaussian_cylinder_inputs_of_localized_cutoffs
    μ X H N hX hH hN y hr hTime hD hInitial hCut
  have hMeas (s : ℝ) : Measurable (fun p : P ↦ X (s, p) - y) :=
    (hX.sub_const y).comp (measurable_const.prodMk measurable_id)
  exact average_curvature_le_of_annular_slice_ae hr hD μ
    (fun s p ↦ X (s, p) - y) (fun s p ↦ N (s, p)) (fun s p ↦ H (s, p)) A
    (fun s _ ↦ hMeas s) (fun s _ p ↦ hNormal (s, p)) hMass hA hHi hWi hHt hWt hG hSlice

end LeanGeometry.Ilmanen1995
