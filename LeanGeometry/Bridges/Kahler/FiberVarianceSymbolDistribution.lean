module

public import LeanGeometry.Geometry.Kahler.FiberVarianceSymbol
public import LeanGeometry.Bridges.Kahler.FiberVarianceRepresentative
import LeanGeometry.Bridges.Kahler.FiberVarianceElliptic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Regularity from the weak chart equation for the weighted fiber Laplacian -/

public section
namespace LeanGeometry.Kahler

open KAWA Distribution LineDeriv MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff Manifold

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)

private theorem ofFun_apply_restrict {U : Opens E} {f : E → ℂ}
    (hf : LocallyIntegrableOn f U volume) (η : 𝓓(U, ℝ)) :
    ofFun U f volume ⊤ η = ∫ x in (U : Set E), η x • f x := by
  rw [ofFun_apply hf, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  have hz : η x = 0 := η.zero_on_compl hx
  rw [hz, zero_smul]

private theorem ofFun_directional_sum_eq_integral {ι κ : Type} [Fintype ι] [Fintype κ]
    {U : Opens E} {f : E → ℂ} (hf : LocallyIntegrableOn f U volume) (η : 𝓓(U, ℝ))
    (v : ι → E) (a : ι → E → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (w : κ → E) (b : κ → E → ℝ) (hb : ∀ j, ContDiff ℝ ∞ (b j)) (d : κ → ℂ) :
    let T := ofFun U f volume ⊤
    (∑ i, T (TestFunction.smulLeftCLM (ha i) (∂_{v i} (∂_{v i} η)))) +
      (∑ j, d j * T (TestFunction.smulLeftCLM (hb j) (∂_{w j} η))) =
      ∫ x in (U : Set E),
        (((∑ i, a i x * fderiv ℝ (fun y ↦ fderiv ℝ (η : E → ℝ) y (v i)) x (v i) : ℝ) : ℂ) +
          (∑ j, d j * ((b j x * fderiv ℝ (η : E → ℝ) x (w j) : ℝ) : ℂ))) * f x := by
  let T := ofFun U f volume ⊤
  let ψ i := TestFunction.smulLeftCLM (ha i) (∂_{v i} (∂_{v i} η))
  let χ j := TestFunction.smulLeftCLM (hb j) (∂_{w j} η)
  change (∑ i, T (ψ i)) + (∑ j, d j * T (χ j)) = _
  have hT (ξ : 𝓓(U, ℝ)) : T ξ = ∫ x in (U : Set E), ξ x • f x :=
    ofFun_apply_restrict hf ξ
  simp_rw [hT, ← integral_const_mul]
  have hψ i : Integrable (fun x ↦ ψ i x • f x) (volume.restrict U) :=
    ((ψ i).integrable_smul hf).restrict
  have hχ j : Integrable (fun x ↦ d j * (χ j x • f x)) (volume.restrict U) :=
    (((χ j).integrable_smul hf).const_mul (d j)).restrict
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hψ i),
    ← integral_finsetSum Finset.univ (fun j _ ↦ hχ j),
    ← integral_add (integrable_finsetSum Finset.univ (fun i _ ↦ hψ i))
      (integrable_finsetSum Finset.univ (fun j _ ↦ hχ j))]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    have h₂ i : (∂_{v i} (∂_{v i} η) : 𝓓(U, ℝ)) x =
        fderiv ℝ (fun y ↦ fderiv ℝ (η : E → ℝ) y (v i)) x (v i) := by
      rw [TestFunction.lineDerivOp_apply_eq_fderiv,
        funext (TestFunction.lineDerivOp_apply_eq_fderiv η (v i))]
    simp only [Complex.real_smul, ← Finset.sum_mul, ← mul_assoc, ← add_mul]
    congr 1
    simp only [Complex.ofReal_sum, ψ, χ, TestFunction.smulLeftCLM_apply, smul_eq_mul, h₂,
      TestFunction.lineDerivOp_apply_eq_fderiv]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {ω₀ : ↥(closedForms n X)}

/-- Local smooth representatives of the null space of the weak chart adjoint.
The chart density may be included in the locally integrable function `f`. -/
theorem IsPositiveForm.exists_smooth_ae_of_chartFiberLaplacian_tests
    (hw : IsPositiveForm ω₀) (Ω : PositiveVolume n X) (e : Chart n X)
    {f : E → ℂ} (hf : LocallyIntegrableOn f (potentialDomain e ⊤) MeasureTheory.volume)
    (ht : ∀ (U : Opens E), U ≤ potentialDomain e ⊤ → ∀ η : 𝓓(U, ℝ),
      (∫ x in (U : Set E), hw.chartFiberLaplacian Ω e η x * f x) = 0)
    {p : E} (hp : p ∈ potentialDomain e ⊤) :
    ∃ (W : Set E) (g : E → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ potentialDomain e ⊤ ∧
      ContDiffOn ℝ ∞ g W ∧ f =ᵐ[MeasureTheory.volume.restrict W] g := by
  obtain ⟨U, v, a, w, b, d, hpU, hU, ha, hb, hs, hformula⟩ :=
    hw.exists_fiberLaplacian_directional_coefficients Ω e hp
  have hfU := hf.mono_set hU
  let T := ofFun U f MeasureTheory.volume ⊤
  have hsm : T.singularSupport = ∅ := by
    apply singularSupport_eq_empty_of_adjoint_tests T v a ha w b hb d hs
    intro η
    rw [ofFun_directional_sum_eq_integral hfU η v a ha w b hb d]
    have hEq := integral_congr_ae (μ := (MeasureTheory.volume : Measure E).restrict (U : Set E)) <|
      (ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦
        congrArg (· * f x) (hformula η η.contDiff x hx).symm
    rw [hEq]
    simp only [neg_mul, integral_neg, ht U hU η, neg_zero]
  have hpS : p ∉ T.singularSupport := by rw [hsm]; exact notMem_empty p
  obtain ⟨W, g, ho, hpW, hWU, hg, he⟩ := exists_smooth_ae_of_notMem_singularSupport hfU hpU hpS
  exact ⟨W, g, ho, hpW, hWU.trans hU, hg, he⟩

end LeanGeometry.Kahler
