module

public import LeanGeometry.Ilmanen1995.SlicewiseCylinderBounds
import all LeanGeometry.Ilmanen1995.SlicewiseCylinderEnergy
import all LeanGeometry.Ilmanen1995.SlicewiseNativeGeometry
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ilmanen (11) on slicewise proper flows, including terminal cylinders

Use the surface bounds (7) and (8) on the original half-open cylinder.
Only after proving integrability do we pass to the real time integral.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem interval_energy_of_lintegral_bound {a t K : ℝ} (hat : a ≤ t) (hK : 0 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ s ∈ Ico a t, 0 ≤ A s)
    (hm : AEStronglyMeasurable A (volume.restrict (Ico a t)))
    (hLe : (∫⁻ s in Ico a t, ENNReal.ofReal (A s)) ≤ ENNReal.ofReal K) :
    IntervalIntegrable A volume a t ∧ 0 ≤ (∫ s in a..t, A s) ∧ (∫ s in a..t, A s) ≤ K := by
  have h₀ : 0 ≤ᵐ[volume.restrict (Ico a t)] A :=
    (ae_restrict_mem measurableSet_Ico).mono hA
  have hi : IntegrableOn A (Ico a t) := ⟨hm,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (hLe.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀] at hLe
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hat,intervalIntegral.integral_of_le hat,
    IntegrableOn,← restrict_Ioo_eq_restrict_Ioc,restrict_Ioo_eq_restrict_Ico]
  exact ⟨hi,integral_nonneg_of_ae h₀,(ENNReal.ofReal_le_ofReal_iff hK).mp hLe⟩

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- Ilmanen (1995), Theorem 4, equation (11), in the smooth material
model with finite capped genus and a centered initial area bound. Only
individual slices must be proper. Smoothness is one-sided at zero and
no velocity equation is needed there. The half-open window may end at
the first singular time, with no terminal slice conditions. -/
public theorem integral_curvature_of_slicewise_proper_flow
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤)
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    let g : ℝ := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    let A := smoothFlowBallEnergy F hF y r
    let energy := (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s)
    IntervalIntegrable A volume (t-r^2) t ∧
      energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
      ∀ ε > 0, (1-ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε := by
  intro g A energy
  let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
  have hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞) :=
    (ENat.natCast_toNat hGenus).ge
  have hg : 0 ≤ g := by unfold g; positivity
  have hc := integralCurvatureConstant_pos
  have hr₂ := sq_pos_of_pos hr
  have hlt := sub_lt_self t hr₂
  let K := 4 * Real.pi * (G : ℝ) + integralCurvatureConstant * D
  have hK : 0 ≤ K := by unfold K; positivity
  have hPart :
      (∀ s ∈ Ico (t-r^2) t, 0 ≤ A s) ∧
      AEStronglyMeasurable A (volume.restrict (Ico (t-r^2) t)) ∧
      (∫⁻ s in Ico (t-r^2) t, ENNReal.ofReal (A s)) ≤ ENNReal.ofReal (r^2*K) := by
    cases isEmpty_or_nonempty M with
    | inl h =>
      have e : A = (fun _ ↦ 0) := by
        funext s
        simp [A,smoothFlowBallEnergy,Measure.eq_zero_of_isEmpty]
      rw [e]
      simp [aestronglyMeasurable_const]
    | inr h =>
      have hsub : Ico (t-r^2) t ⊆ Ico 0 T := Ico_subset_Ico hTime ht
      let V (q : ℝ × M) := materialImmersionMeanCurvature (fun w ↦ F (q.1,w)) q.2
      let A₂ (q : ℝ × M) := materialImmersionSecondFundamentalSq (fun w ↦ F (q.1,w)) q.2
      have hMeas := measurable_smoothFlowBallLIntegral_Ico F hF hImm hFlow y r
      obtain ⟨hArea,hH⟩ := area_and_meanCurvature_of_slicewise_proper_flow F hF hImm hProper
        hFlow y hD hInitial hr hTime ht
      have hr' : 0 < 2*r := by positivity
      refine slicewise_ball_energy_estimate hr hD hG (smoothFlowArea F hF) F V A₂ y hMeas ?_
        (fun s hs ↦ hArea s (hsub hs) _ hr') (hH _ (right_mem_Ioc.mpr hr'))
      intro s hs
      have hst := hsub hs
      have hReg := contMDiff_nativeFlowSlice hF s hst
      obtain ⟨S,hP,hH,hμ,hA⟩ := exists_native_proper_slice (fun x ↦ F (s,x))
        (hReg.of_le (by simp)) (hImm s hst) (hProper s hst)
        _ (smoothFlowArea_spec F hF hst)
      exact ⟨S,hP,hH,hμ,hA,by rw [hP]; exact hReg⟩
  obtain ⟨hi,h₀,hB⟩ := interval_energy_of_lintegral_bound hlt.le (mul_nonneg hr₂.le hK) A
    hPart.1 hPart.2.1 hPart.2.2
  have hEnergy : energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D := by
    refine (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hr₂.le)).trans_eq ?_
    rw [inv_mul_cancel_left₀ hr₂.ne']
    change 4 * Real.pi * (G : ℝ) + _ = 8 * Real.pi * ((G : ℝ) / 2) + _
    ring
  exact ⟨hi,hEnergy,curvature_bound_for_all_parameters_of_annular_average
    (mul_nonneg (inv_nonneg.mpr hr₂.le) h₀) hD hg hEnergy⟩

end LeanGeometry.Ilmanen1995
