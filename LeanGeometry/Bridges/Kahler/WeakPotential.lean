module

public import LeanGeometry.Bridges.Kahler.WeakLeviIBP
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # Regular representatives of local weak potentials

In one regular Euclidean chart, compare a locally integrable potential
with a classical one. Tracing the directional tests gives a harmonic
difference in the weak sense. Weyl's lemma supplies a classical
representative of that difference. To recover the entire Levi form
we return to the individual tests after changing representatives.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace InnerProductSpace Laplacian
open scoped Distributions ContDiff

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

private noncomputable def quarterTurn : E ≃ₗᵢ[ℝ] E where
  toFun v := Complex.I • v
  invFun v := (-Complex.I) • v
  left_inv v := by simp [smul_smul]
  right_inv v := by simp [smul_smul]
  map_add' := smul_add _
  map_smul' _ _ := smul_comm _ _ _
  norm_map' v := by simp [norm_smul]

private theorem integral_laplacian_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hf : LocallyIntegrableOn f U volume) (η : 𝓓(U, ℝ)) :
    (∫ x, Δ (η : E → ℝ) x • f x) = ∑ i, ∫ x, weakLevi η (b i) x * f x := by
  have hΔ (x : E) : Δ (η : E → ℝ) x = ∑ i, weakLevi η (b i) x := by
    have h₁ : ContDiff ℝ 1 (fderiv ℝ (η : E → ℝ)) := η.contDiff.fderiv_right (by simp)
    have hd := h₁.differentiable one_ne_zero x
    have hb := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd
    have hJ : Δ (η : E → ℝ) x =
        ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (η : E → ℝ) y (Complex.I • b i)) x
          (Complex.I • b i) :=
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (b.map quarterTurn) hd
    simp only [weakLevi, ← Finset.sum_div, Finset.sum_add_distrib, ← hb, ← hJ]
    ring
  simp_rw [hΔ, smul_eq_mul, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ ↦ integrable_weakLevi_test_mul hf η (b i)

/-- A locally integrable distributional potential for a given Levi form
has a classical representative wherever a classical comparison potential
exists. Values of `H` off the open set play no role. -/
theorem exists_contDiffOn_of_weakLevi {ψ φ : E → ℝ} {H : E → E → ℝ}
    (hψ : LocallyIntegrableOn ψ U volume) (hφ : ContDiffOn ℝ ∞ φ U)
    (hH : ∀ v x, x ∈ U → weakLevi φ v x = H v x)
    (heq : ∀ v (η : 𝓓(U, ℝ)), (∫ x, weakLevi η v x * ψ x) = ∫ x, η x * H v x) :
    ∃ ψ' : E → ℝ, ψ =ᵐ[volume.restrict U] ψ' ∧ ContDiffOn ℝ ∞ ψ' U ∧
      ∀ v x, x ∈ U → weakLevi ψ' v x = H v x := by
  have hi : LocallyIntegrableOn φ U volume :=
    hφ.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have ht (v : E) (η : 𝓓(U, ℝ)) :
      (∫ x, weakLevi η v x * ψ x) = ∫ x, weakLevi η v x * φ x := by
    rw [heq, integral_weakLevi_eq (hφ.of_le (by simp))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ U
    · exact congrArg (η x * ·) (hH v x hx).symm
    · simp [η.zero_on_compl hx]
  have hw := TauCeti.weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq hψ hi fun η ↦ by
    let b := stdOrthonormalBasis ℝ E
    rw [integral_laplacian_eq_sum b hψ, integral_laplacian_eq_sum b hi]
    exact Finset.sum_congr rfl fun i _ ↦ ht (b i) η
  obtain ⟨u, hu, hae⟩ := hw.exists_harmonicOnNhd_ae_eq
  have huSmooth : ContDiffOn ℝ ∞ u U := hu.analyticOnNhd.contDiffOn_of_completeSpace
  have hc := huSmooth.add hφ
  have he : ψ =ᵐ[volume.restrict U] u + φ := by
    filter_upwards [hae] with x hx
    exact sub_eq_iff_eq_add.mp hx
  refine ⟨u + φ, he, hc, fun v x hx ↦ ?_⟩
  rw [← hH v x hx]
  refine eqOn_of_integral_test_mul_eq (continuousOn_weakLevi (hc.of_le (by simp)) v)
    (continuousOn_weakLevi (hφ.of_le (by simp)) v) ?_ hx
  intro η
  rw [← integral_weakLevi_eq (hc.of_le (by simp)), ← integral_weakLevi_eq (hφ.of_le (by simp)), ← ht]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet] at he
  filter_upwards [he] with y hy
  by_cases hyU : y ∈ U
  · simp [hy hyU]
  · simp [weakLevi_test_zero_of_notMem η v hyU]

end LeanGeometry.Kahler
