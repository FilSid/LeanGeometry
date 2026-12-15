module

public import LeanGeometry.Ilmanen1995.SlicewiseGaussianDefect
public import LeanGeometry.Ilmanen1995.WeakAreaBlowup
import all LeanGeometry.Ilmanen1995.NativeGaussianWindow
import all LeanGeometry.Ilmanen1995.GaussianTestCorrection
import all LeanGeometry.Ilmanen1995.InverseGaussianTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Signed tests of the normalized material area -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem normalized_mass_one_side [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (S : ℝ → ProperImmersedSurfaceSlice M E)
    (hS : ∀ s ∈ Ico 0 T, (S s).position = (fun x ↦ F (s,x)) ∧
      (S s).meanCurvature = materialImmersionMeanCurvature (fun w ↦ F (s,w)) ∧
      (S s).area = smoothFlowArea F hF s)
    {ε : ℝ} (hε : 0 < ε) {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    let μ := smoothFlowArea F hF
    let Z (s : ℝ) := (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (s,x)-y) s) ∂μ s).toReal
    let ν (s : ℝ) := parabolicAreaRescale y (Real.sqrt (T-s))
      ((μ s).map (fun x ↦ F (s,x)))
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      (∫ z, f z ∂ν b) - ∫ z, f z ∂ν a ≤ c * (Z a - Z b) + ε * (D/(T-b)) * (b-a) := by
  intro μ Z ν
  obtain ⟨c,K,hc₀,h⟩ := exists_GaussianAdmissible hf hc hε
  refine ⟨c,hc₀,fun a b ha hab hb ↦ ?_⟩
  have htest (s : ℝ) (hs : s ∈ Icc a b) := by
    have ht := hs.2.trans_lt hb
    have hp := ha.trans_le hs.1
    have hm := (gaussian_mass_and_dissipation_of_slicewise_proper_flow F hF hImm
      hp.le le_rfl ht ht hProper hFlow y hD hInitial).1
    have hx := (contMDiff_nativeFlowSlice hF s ⟨hp.le,ht⟩).continuous.measurable
    exact h.normalized_test hx hf.continuous y ht (hm.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hafin,hea⟩ := htest a (left_mem_Icc.mpr hab)
  obtain ⟨_,heb⟩ := htest b (right_mem_Icc.mpr hab)
  have he := (le_add_right le_rfl).trans (h.native_estimate F hF hImm hProper hFlow
    y hD hInitial S hS ha hab hb hb)
  have he' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hafin,ENNReal.ofReal_ne_top⟩) he
  have hτ := sub_pos.mpr hb
  rw [ENNReal.toReal_add hafin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg hε.le (div_nonneg hD hτ.le)) (sub_nonneg.mpr hab)),hea,heb] at he'
  change c*Z b + (∫ z, f z ∂ν b) ≤ c*Z a + (∫ z, f z ∂ν a) + _ at he'
  linarith only [he']

/-- On every positive-time window the oscillation of a signed
normalized test is controlled by a fixed multiple of the Gaussian mass
drop and an arbitrarily small multiple of the relative duration. -/
public theorem normalized_mass_oscillation_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) :
    let μ := smoothFlowArea F hF
    let Z (s : ℝ) := (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (s,x)-y) s) ∂μ s).toReal
    let ν (s : ℝ) := parabolicAreaRescale y (Real.sqrt (T-s))
      ((μ s).map (fun x ↦ F (s,x)))
    AntitoneOn Z (Ico 0 T) ∧ (∀ s ∈ Ico 0 T, Z s ∈ Icc 0 D) ∧
      ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ∀ ε : ℝ, 0 < ε →
        ∃ c : ℝ, 0 ≤ c ∧ ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
          |(∫ z, f z ∂ν b) - ∫ z, f z ∂ν a| ≤ c * (Z a - Z b) + ε * (D/(T-b)) * (b-a) := by
  intro μ Z ν
  obtain ⟨S,hS,hd,_,h₀⟩ := gaussian_defect_of_slicewise_proper_flow
    F hF hImm hProper hFlow y hD hInitial hT
  let m (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (s,x)-y) s) ∂μ s
  have hm (s : ℝ) (hs : s ∈ Ico 0 T) : m s ≤ ENNReal.ofReal D :=
    (le_add_right le_rfl).trans ((hd _ _ le_rfl hs.1 hs.2).trans h₀)
  have hZ : AntitoneOn Z (Ico 0 T) := fun a ha b hb hab ↦
    ENNReal.toReal_mono ((hm _ ha).trans_lt ENNReal.ofReal_lt_top).ne
      ((le_add_right le_rfl).trans (hd _ _ ha.1 hab hb.2))
  refine ⟨hZ,fun s hs ↦ ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hm s hs)).trans_eq (ENNReal.toReal_ofReal hD)⟩,fun f hf hc ε hε ↦ ?_⟩
  obtain ⟨c,hc₀,h1⟩ := normalized_mass_one_side F hF hImm hProper hFlow y hD hInitial
    S hS hε hf hc
  obtain ⟨d,hd₀,h2⟩ := normalized_mass_one_side F hF hImm hProper hFlow y hD hInitial
    S hS hε hf.neg hc.neg
  refine ⟨max c d,hc₀.trans (le_max_left _ _),fun a b ha hab hb ↦ ?_⟩
  have hba := sub_nonneg.mpr (hZ ⟨ha.le,hab.trans_lt hb⟩ ⟨ha.le.trans hab,hb⟩ hab)
  refine abs_le'.mpr ⟨(h1 a b ha hab hb).trans
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left c d) hba) le_rfl),?_⟩
  have hu := h2 a b ha hab hb
  simp only [integral_neg] at hu
  rw [neg_sub,← neg_sub_neg]
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right c d) hba) le_rfl)

end LeanGeometry.Ilmanen1995
