module

public import LeanGeometry.Ilmanen1995.GaussianCylinder
public import LeanGeometry.Ilmanen1995.LocalGaussianCutoff
import Mathlib.Tactic.Positivity

/-! # Normalized Ecker cutoff on a closed time window -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

/-- Integrating the differentiated cutoff mass and its real defect over
time gives the normalized Ecker inequality. -/
public theorem gaussian_integrated_normalized_cutoff_of_mass_deriv
    {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Kernel ℝ M) [IsSFiniteKernel μ]
    (F : ℝ × M → E) (δ : ℝ × M → ℝ) {t T : ℝ} (ht : 0 ≤ t) (hT : t < T)
    (j : ℕ) :
    let R := (j : ℝ) + 1
    let Φ (s : ℝ) (p : M) := Huisken1990.backwardGaussian 2 T (F (s,p)) s
    let P (s : ℝ) (p : M) := eckerCutoff 2 R 0 (F (s,p)) s
    let m (s : ℝ) (p : M) := P s p * Φ s p
    let w (s : ℝ) (p : M) := m s p * δ (s,p)
    let d (s : ℝ) (p : M) := ‖F (s,p)‖ ^ 2 + 4 * s
    let Mass (s : ℝ) := ∫ p, m s p ∂(μ s)
    let Diss (s : ℝ) := ∫ p, w s p ∂(μ s)
    (∀ s ∈ Icc 0 t, ∀ p, 0 ≤ δ (s,p)) →
    (∀ s ∈ Icc 0 t, Integrable (m s) (μ s)) →
    (∀ s ∈ Icc 0 t, Integrable (w s) (μ s)) →
    ContinuousOn Mass (Icc 0 t) → ContinuousOn Diss (Icc 0 t) →
    (∀ s ∈ Ioo 0 t, ∃ q : ℝ, HasDerivAt Mass q s ∧ q ≤ -Diss s) →
    (∫⁻ p, ENNReal.ofReal (Φ t p) * expandingParabolicCutoff j (d t p) ∂(μ t)) +
      (∫⁻ s in Ioc 0 t, ∫⁻ p, ENNReal.ofReal (Φ s p * δ (s,p)) *
        expandingParabolicCutoff j (d s p) ∂(μ s)) ≤
      ∫⁻ p, ENNReal.ofReal (Φ 0 p) * expandingParabolicCutoff j (d 0 p) ∂(μ 0) := by
  intro R Φ P m w d Mass Diss hδ hM hW hMC hWC hDeriv
  let c := (R ^ 6)⁻¹
  have hR : 0 < R := by dsimp [R]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hφ (s : ℝ) (hs : s ∈ Icc 0 t) (p : M) : 0 ≤ Φ s p :=
    (Huisken1990.backwardGaussian_pos _ (hs.2.trans_lt hT) _).le
  have hP (s : ℝ) (p : M) : 0 ≤ P s p := by unfold P eckerCutoff; positivity
  have hE (s : ℝ) (p : M) :
      expandingParabolicCutoff j (d s p) = ENNReal.ofReal (c * P s p) := by
    rw [expandingParabolicCutoff_eq_inv_sixth]
    unfold c P d R eckerCutoff eckerCutoffArgument
    rw [inv_pow, max_comm]
    congr 3
    push_cast
    ring_nf
  have hMc (s : ℝ) : (∫ p, c * m s p ∂(μ s)) = c * Mass s :=
    MeasureTheory.integral_const_mul _ _
  have hWc (s : ℝ) : (∫ p, c * w s p ∂(μ s)) = c * Diss s :=
    MeasureTheory.integral_const_mul _ _
  have hOut := lintegral_mass_add_dissipation_le_of_hasDerivAt μ ht
    (fun s p ↦ c * m s p) (fun s p ↦ c * w s p)
    (fun s hs ↦ (hM s hs).const_mul c) (fun s hs ↦ (hW s hs).const_mul c)
    (fun s hs p ↦ mul_nonneg hc (mul_nonneg (hP s p) (hφ s hs p)))
    (fun s hs p ↦ mul_nonneg hc (mul_nonneg (mul_nonneg (hP s p) (hφ s hs p)) (hδ s hs p)))
    (fun s ↦ c * deriv Mass s)
    ((continuousOn_const.mul hMC).congr (fun s _ ↦ hMc s))
    ((continuousOn_const.mul hWC).congr (fun s _ ↦ hWc s))
    (fun s hs ↦ by
      obtain ⟨q,hq,_⟩ := hDeriv s hs
      rw [hq.deriv]
      exact (hq.const_mul c).congr_of_eventuallyEq (Eventually.of_forall hMc))
    (fun s hs ↦ by
      obtain ⟨q,hq,hNeg⟩ := hDeriv s hs
      change c * deriv Mass s + (∫ p, c * w s p ∂(μ s)) ≤ 0
      rw [hWc, hq.deriv, ← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos hc (by linarith))
  have hMassNorm (s : ℝ) (p : M) :
      ENNReal.ofReal (c * m s p) = ENNReal.ofReal (Φ s p) * expandingParabolicCutoff j (d s p) := by
    rw [hE, mul_comm (ENNReal.ofReal (Φ s p)), ← ENNReal.ofReal_mul (mul_nonneg hc (hP s p))]
    congr 1
    dsimp only [m]
    ring
  have hDefectNorm (s : ℝ) (p : M) :
      ENNReal.ofReal (c * w s p) =
        ENNReal.ofReal (Φ s p * δ (s,p)) * expandingParabolicCutoff j (d s p) := by
    rw [hE, mul_comm (ENNReal.ofReal (Φ s p * δ (s,p))),
      ← ENNReal.ofReal_mul (mul_nonneg hc (hP s p))]
    congr 1
    dsimp only [m, w]
    ring
  simpa only [hMassNorm, hDefectNorm] using hOut

end LeanGeometry.Ilmanen1995
