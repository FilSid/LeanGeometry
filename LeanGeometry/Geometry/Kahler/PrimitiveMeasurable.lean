module

public import LeanGeometry.Geometry.Kahler.PositiveForms
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! # Measurability from weak Hermitian line tests

Local integrability of the line coefficients implies measurability
up to null sets of the base determinant. Polarization is performed
before taking the finite expansion of the determinant.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex MeasureTheory Set

variable {d : ℕ} {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] {μ : Measure E}
local notation "V" => (Fin d → ℂ)
local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- The determinant of a weak Hermitian matrix is measurable almost
everywhere on the base, directly from the weak line coefficients. -/
theorem aemeasurable_det_of_lines {B : Set E} (hB : MeasurableSet B)
    {β : E → M} (hβ : ∀ x ∈ B, (β x).IsHermitian)
    (hL : ∀ v : V, LocallyIntegrableOn (fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re) B μ) :
    AEMeasurable (fun x ↦ (β x).det.re) (μ.restrict B) := by
  have h (v : V) := (hL v).aestronglyMeasurable.aemeasurable
  have hr (u v : V) : AEMeasurable (fun x ↦ (star u ⬝ᵥ (β x *ᵥ v)).re) (μ.restrict B) := by
    refine ((((h (u + v)).sub (h u)).sub (h v)).div_const (4 : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem hB] with x hx
    simp only [Pi.sub_apply,star_add,mulVec_add,add_dotProduct,dotProduct_add,
      ← star_hermitian_pairing (hβ x hx) u v,Complex.star_def,add_re,conj_re]
    ring
  have he (i j : Fin d) : AEMeasurable (fun x ↦ β x i j) (μ.restrict B) := by
    let u : V := Pi.single i 1
    let v : V := Pi.single j 1
    have h₁ := hr u v
    have h₂ := hr u (I • v)
    simp only [mulVec_smul,dotProduct_smul,smul_eq_mul,I_mul_re,
      u,v,Pi.star_single,star_one,single_dotProduct,one_mul,mulVec_single_one,
      Matrix.col_apply] at h₁ h₂
    refine ((Complex.continuous_ofReal.measurable.comp_aemeasurable h₁).add
      ((Complex.continuous_ofReal.measurable.comp_aemeasurable h₂.neg).mul (aemeasurable_const (b := I)))).congr ?_
    exact Filter.Eventually.of_forall fun x ↦ by simp [Complex.re_add_im]
  have hd : AEMeasurable (fun x ↦ (β x).det) (μ.restrict B) := by
    simp only [Matrix.det_apply']
    exact Finset.aemeasurable_fun_sum _ fun σ _ ↦ aemeasurable_const.mul
      (Finset.aemeasurable_fun_prod _ fun i _ ↦ he (σ i) i)
  exact Complex.continuous_re.measurable.comp_aemeasurable hd

end LeanGeometry.Kahler
