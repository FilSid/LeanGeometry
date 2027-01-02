module

public import LeanGeometry.Ilmanen1995.SharpTheorem3
public import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Positivity

/-! # The signed estimate without a finiteness assumption on the outer ball -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [T2Space M] [BorelSpace M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [FiniteDimensional ℝ E]

private theorem signed_of_truncated (u v : ℝ) (hv : 0 ≤ v) (c : ℝ) (hc : 0 ≤ c)
    (b : ℝ≥0∞) (h : ENNReal.ofReal u * ENNReal.ofReal v + ENNReal.ofReal c ≤ b) :
    ((u * v : ℝ) : EReal) ≤ (b : EReal) - (c : EReal) := by
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  have hs := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  rw [EReal.coe_ennreal_add,EReal.coe_ennreal_mul,EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal,EReal.coe_ennreal_ofReal,max_eq_left hv,
    max_eq_left hc] at hs
  rw [← EReal.coe_mul] at hs
  exact le_trans (add_le_add_left (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_right (le_max_left ..) hv)) _) hs

/-- The signed form of equation (10) for the sharp uniform interval.
The integral on the inner ball is finite. The entire outer expression
can be infinite. In particular a negative factor on the left keeps
its original sign. -/
public theorem theorem3_sharp_signed_Icc
    {y : E} {R ε : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) (hε : 0 < ε) (hε₃ : ε ≤ 3) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    (((1 - ε) * (∫ x in B, materialImmersionSecondFundamentalSq X x ∂μ) : ℝ) : EReal) ≤
      ((∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) : EReal) +
      ((4 * Real.pi : ℝ) : EReal) * (ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) : EReal) +
      ((24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2) : ℝ) : EReal) *
        (materialImmersionAnnularAreaRatio X μ y R : EReal) -
      ((8 * Real.pi * (ConnectedComponents.mk '' B).ncard : ℝ) : EReal) := by
  intro X μ B B'
  let A := materialImmersionSecondFundamentalSq X
  have hA : IntegrableOn A B μ ∧ 0 ≤ᵐ[μ.restrict B] A := by
    rcases isEmpty_or_nonempty M with h | h
    · exact ⟨by
        unfold IntegrableOn
        rw [Measure.eq_zero_of_isEmpty (μ.restrict B)]
        exact integrable_zero_measure, ae_of_all _ fun x ↦ isEmptyElim x⟩
    obtain ⟨S,hX,hμ,_,hA⟩ := exists_relativeSlice_of_smoothImmersion F hProper hF hImm
    have h' := S.integrableOn_secondFundamentalSq_unit hR
    dsimp only at h'
    rw [hX,hμ,hA] at h'
    exact h'
  have h := theorem3_sharp_Icc F hProper hF hImm hR hε hε₃
  dsimp only at h
  have ha := ofReal_integral_eq_lintegral_ofReal hA.1 hA.2
  change ENNReal.ofReal (1 - ε) * (∫⁻ x in B, ENNReal.ofReal (A x) ∂μ) + _ ≤ _ at h
  rw [← ha] at h
  have hs := signed_of_truncated _ _ (integral_nonneg_of_ae hA.2) _ (by positivity) _ h
  have h₁ : 0 ≤ (4 * Real.pi : ℝ) := by positivity
  have h₂ : 0 ≤ 24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2) := by positivity
  rw [EReal.coe_ennreal_add,EReal.coe_ennreal_add,EReal.coe_ennreal_mul,EReal.coe_ennreal_mul,
    EReal.coe_ennreal_ofReal,EReal.coe_ennreal_ofReal,max_eq_left h₁,
    max_eq_left h₂] at hs
  exact hs

end LeanGeometry.Ilmanen1995
