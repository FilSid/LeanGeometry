module

public import LeanGeometry.Ilmanen1995.SharpTheorem3
import LeanGeometry.Ilmanen1995.MaterialMeanCurvature
import LeanGeometry.Ilmanen1995.EmptyMaterialSurface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed finite form of Ilmanen (1995), Theorem 3 -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ENNReal ContDiff Manifold

private theorem signed_of_rearranged {a h ε R : ℝ} {c : ℕ} {G : ℕ∞} {D : ℝ≥0∞}
    (hR : 1 < R) (hε : 0 < ε) (ha : 0 ≤ a) (hh : 0 ≤ h) (hG : G ≠ ⊤) (hD : D ≠ ⊤)
    (he : ENNReal.ofReal (1-ε) * ENNReal.ofReal a + ENNReal.ofReal (8 * Real.pi * c) ≤
      ENNReal.ofReal h + ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal G +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) * D) :
    (1-ε) * a ≤ h + 8 * Real.pi * ((G.toNat : ℝ) / 2) - 8 * Real.pi * c +
      24 * Real.pi * D.toReal * R ^ 2 / (ε * (R-1)^2) := by
  let C := 24 * Real.pi * R^2 / (ε * (R-1)^2)
  have hC : 0 ≤ C := by
    have : 0 < R := zero_lt_one.trans hR
    unfold C
    positivity
  have hg : ENNReal.ofReal (G.toNat : ℝ) = ENat.toENNReal G := by
    rw [ENNReal.ofReal_natCast,← ENat.toENNReal_coe,ENat.natCast_toNat_eq_self.mpr hG]
  have h' : (1-ε) * a + 8 * Real.pi * c ≤ h + 4 * Real.pi * G.toNat + C * D.toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul' ha,
      ENNReal.ofReal_add (by positivity : 0 ≤ h + 4 * Real.pi * G.toNat) (by positivity),
      ENNReal.ofReal_add hh (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi),
      hg, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hD]
    exact he
  rw [show 24 * Real.pi * D.toReal * R ^ 2 / (ε * (R-1)^2) = C * D.toReal by unfold C; ring]
  linarith only [h']

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [T2Space M] [BorelSpace M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [FiniteDimensional ℝ E]

/-- The ordinary signed inequality (10) with the printed annular area
ratio. Only the three data on the right are required to be finite.
In particular the curvature term retains its negative coefficient for
ε > 1 and its integrability follows from the relative proper immersion. -/
public theorem theorem3_sharp_real_Icc
    {y : E} {R ε : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) (hε : 0 < ε) (hε₃ : ε ≤ 3) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    let g₂ := materialTwiceCappedGenus 2 (univ : Set M)
    let D := materialImmersionAnnularAreaRatio X μ y R
    (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) ≠ ⊤ →
    g₂ ≠ ⊤ → D ≠ ⊤ →
    (1 - ε) * (∫ x in B, materialImmersionSecondFundamentalSq X x ∂μ) ≤
      (∫ x in B', ‖materialImmersionMeanCurvature X x‖ ^ 2 ∂μ) +
      8 * Real.pi * ((g₂.toNat : ℝ) / 2) -
      8 * Real.pi * (ConnectedComponents.mk '' B).ncard +
      24 * Real.pi * D.toReal * R ^ 2 / (ε * (R - 1) ^ 2) := by
  intro X μ B B' g₂ D hFin hG hD
  have hEstimate := theorem3_sharp_Icc F hProper hF hImm hR hε hε₃
  cases isEmpty_or_nonempty M with
  | inl h =>
    simp [B,componentImage_ncard_of_isEmpty,μ,X,D,g₂,
      Measure.eq_zero_of_isEmpty (materialImmersionArea (fun x ↦ (F x : E)) hF),
      materialImmersionAnnularAreaRatio,materialTwiceCappedGenus_of_isEmpty]
  | inr h =>
    obtain ⟨S,hpos,hArea,hH,hA⟩ := exists_relativeSlice_of_smoothImmersion F hProper hF hImm
    have hInt := S.integrableOn_secondFundamentalSq_unit hR
    rw [hA,hArea,hpos] at hInt
    have hCont : Continuous S.meanCurvature :=
      continuous_materialMeanCurvature _ _ _ _ S.inverse_eq S.transitions
        (fun j ↦ (S.smooth j).of_le (by decide)) S.frameIndependent
    rw [hH] at hCont
    have hPos : 0 ≤ᵐ[μ.restrict B'] (fun x ↦ ‖materialImmersionMeanCurvature X x‖ ^ 2) :=
      Eventually.of_forall fun _ ↦ sq_nonneg _
    have hHInt : IntegrableOn (fun x ↦ ‖materialImmersionMeanCurvature X x‖ ^ 2) B' μ :=
      ⟨(hCont.norm.pow 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hPos).mpr (lt_top_iff_ne_top.mpr hFin)⟩
    refine signed_of_rearranged hR hε (integral_nonneg_of_ae hInt.2)
      (integral_nonneg_of_ae hPos) hG hD ?_
    rw [ofReal_integral_eq_lintegral_ofReal hHInt hPos,
      ofReal_integral_eq_lintegral_ofReal hInt.1 hInt.2]
    exact hEstimate

end LeanGeometry.Ilmanen1995
