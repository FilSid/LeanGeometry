module

public import LeanGeometry.Geometry.Kahler.PrimitiveMeasure
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-! # Identifying a base measure from first derivatives

TauCeti's constancy theorem identifies the functional on smooth
tests. A compact exhaustion then gives equality of the measures on
the whole open base, including the boundary condition.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace Set Filter LineDeriv
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A nonzero measure concentrated in a connected open set of finite
Haar measure is a positive constant times the restricted Haar measure
when it annihilates every derivative of a smooth compact test. -/
theorem measure_eq_smul_restrict_of_derivatives {B : Opens E} (hB : IsConnected (B : Set E))
    {μ : Measure E} (hμ : ∀ᵐ x ∂μ, x ∈ B) (hne : μ ≠ 0)
    (hfin : ∀ K : Set E, K ⊆ B → IsCompact K → μ K < ⊤)
    (hd : ∀ v : E, ∀ η : 𝓓(B, ℝ), (∫ x, fderiv ℝ η x v ∂μ) = 0)
    (ν : Measure E) [ν.IsAddHaarMeasure] (hν : ν B < ⊤) :
    ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • (ν.restrict (B : Set E)) := by
  have hloc : LocallyIntegrableOn (fun _ ↦ (1 : ℝ)) B μ := by
    refine (locallyIntegrableOn_iff B.isOpen.isLocallyClosed).mpr fun K hk hc ↦ ?_
    exact integrableOn_const (hfin K hk hc).ne eNorm_ne_top
  let T : 𝓓'(B, ℝ) := Distribution.ofFun B (fun _ ↦ (1 : ℝ)) μ ⊤
  have ht (η : 𝓓(B, ℝ)) : T η = ∫ x, η x ∂μ := by
    unfold T
    simp only [Distribution.ofFun_apply hloc,smul_eq_mul,mul_one]
  have hT (v : E) : ∂_{v} T = 0 := by
    ext η
    rw [Distribution.lineDerivOp_apply_apply,map_neg,ht]
    simp only [TestFunction.lineDerivOp_apply_eq_fderiv,hd,neg_zero]
    rfl
  obtain ⟨c,hc,_⟩ :=
    Distribution.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero T ν hB hT
  have he (η : 𝓓(B, ℝ)) : (∫ x, η x ∂μ) = (∫ x, η x ∂ν) * c := by
    have hj : LocallyIntegrableOn (fun _ ↦ c) B ν := locallyIntegrableOn_const c
    rw [← ht,hc,Distribution.ofFun_apply hj]
    simp only [smul_eq_mul,integral_mul_const]
  have hnon : 0 ≤ c := by
    obtain ⟨η,_,h₀,h₁⟩ :=
      TestFunction.exists_nonneg_integral_eq_one (Ω := B) (μ := ν) (n := ⊤)
        B.isOpen hB.nonempty (Subset.rfl)
    have h := he η
    rw [h₁,one_mul] at h
    exact h ▸ integral_nonneg h₀
  have hident : μ = ENNReal.ofReal c • (ν.restrict (B : Set E)) := by
    have : IsFiniteMeasure (ν.restrict (B : Set E)) := ⟨by simpa only [Measure.restrict_apply_univ] using hν⟩
    have : IsFiniteMeasure (ENNReal.ofReal c • (ν.restrict (B : Set E))) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine measure_eq_of_integral_test (B := B) hμ ?_ ?_ ?_
    · exact Measure.ae_smul_measure (ae_restrict_mem B.isOpen.measurableSet) _
    · intro η
      simpa only [smul_eq_mul,mul_one] using η.integrable_smul hloc
    · intro η
      rw [he,integral_smul_measure,ENNReal.toReal_ofReal hnon,smul_eq_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (η.tsupport_subset h)),mul_comm]
  refine ⟨c,hnon.lt_of_ne ?_,hident⟩
  rintro rfl
  exact hne (by simpa using hident)

end LeanGeometry.Kahler
