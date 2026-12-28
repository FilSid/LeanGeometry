module

public import LeanGeometry.Geometry.Kahler.FiberDensityEstimate
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Local L¹ error for pushforwards of block determinants

For an ordered pair of densities, pushing both forward preserves the L¹
difference on each measurable preimage. Apply this to the two terms in
the block determinant estimate of Xu–Zhang Lemma 3.4.
-/

public section

namespace LeanGeometry.Kahler
open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology ComplexOrder

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure X} {μ : Measure Y} [SigmaFinite μ] {π : X → Y}

private theorem withDensity_add_of_le {u v : X → ℝ}
    (hu : Measurable u) (h₀ : ∀ᵐ x ∂ν, 0 ≤ u x) (huv : u ≤ᵐ[ν] v) :
    ν.withDensity (fun x ↦ ENNReal.ofReal (u x)) +
      ν.withDensity (fun x ↦ ENNReal.ofReal (v x - u x)) =
      ν.withDensity (fun x ↦ ENNReal.ofReal (v x)) := by
  rw [← withDensity_add_left hu.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [h₀, huv] with x hx hx'
  rw [Pi.add_apply, ← ENNReal.ofReal_add hx (sub_nonneg.mpr hx'), add_sub_cancel]

/-- Pushforward preserves order of nonnegative densities. For ordered
inputs, it also preserves the L¹ distance on every measurable preimage,
even when neither measure has finite total mass. -/
theorem ae_le_and_eLpNorm_sub_eq_of_map_withDensity
    (hπ : Measurable π) {u v : X → ℝ} {g f : Y → ℝ}
    (hu : Measurable u) (h₀ : ∀ᵐ x ∂ν, 0 ≤ u x) (huv : u ≤ᵐ[ν] v)
    (hg : Measurable g) (hf : AEMeasurable f μ) (hg₀ : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hf₀ : ∀ᵐ y ∂μ, 0 ≤ f y)
    (h₁ : (ν.withDensity (fun x ↦ ENNReal.ofReal (u x))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (h₂ : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    g ≤ᵐ[μ] f ∧ ∀ K : Set Y, MeasurableSet K →
      eLpNorm (f - g) 1 (μ.restrict K) =
        ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (v x - u x) ∂ν := by
  have hadd := congrArg (Measure.map π) (withDensity_add_of_le hu h₀ huv)
  rw [Measure.map_add _ _ hπ, h₁, h₂] at hadd
  have hle : g ≤ᵐ[μ] f := by
    have hle' : (fun y ↦ ENNReal.ofReal (g y)) ≤ᵐ[μ] (fun y ↦ ENNReal.ofReal (f y)) := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hg.ennreal_ofReal
      intro s hs _
      rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, ← hadd]
      exact Measure.le_add_right le_rfl s
    filter_upwards [hle', hf₀] with y hy hy'
    exact (ENNReal.ofReal_le_ofReal_iff hy').mp hy
  refine ⟨hle, ?_⟩
  intro K hK
  have h := (Measure.add_right_inj _ _ _).mp
    ((withDensity_add_of_le hg hg₀ hle).trans hadd.symm)
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.sub hg.aemeasurable).aestronglyMeasurable.restrict,
    ← withDensity_apply _ (hπ hK), ← Measure.map_apply hπ hK, ← h, withDensity_apply _ hK]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hle] with y hy
  exact Real.eNorm_eq_ofReal (sub_nonneg.mpr hy)


/-- Local convergence in Xu–Zhang Lemma 3.4 after the fiber cohomology
identity and the first mass estimate. Work on a fixed coordinate ball,
with `K` a measurable subset. The weight `w` absorbs the collapsing
normalization and any reference-density factor. The input on the Schur
trace is the mass of the first mixed term alone. -/
theorem tendsto_eLpNorm_of_schur_mass {I : Type*} {l : Filter I} {r d : ℕ}
    (hπ : Measurable π) {K : Set Y} (hK : MeasurableSet K)
    {β : Y → Matrix (Fin d) (Fin d) ℂ}
    {H : I → X → Matrix (Fin d) (Fin d) ℂ}
    {B : I → X → Matrix (Fin d) (Fin r) ℂ}
    {D : I → X → Matrix (Fin r) (Fin r) ℂ}
    {w : I → X → ℝ} {f : I → Y → ℝ} {g : Y → ℝ} {C : ℝ}
    (hblock : ∀ j, ∀ᵐ x ∂ν,
      0 ≤ w j x ∧ (β (π x)).PosSemidef ∧
      (fromBlocks (H j x) (B j x) (B j x)ᴴ (D j x)).PosSemidef ∧
      (D j x).PosDef ∧ (β (π x) + H j x).trace.re ≤ C)
    (hm : ∀ j, Measurable (fun x ↦ w j x * ((D j x).det.re * (β (π x)).det.re)))
    (hg : Measurable g) (hg₀ : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hf : ∀ j, AEMeasurable (f j) μ) (hf₀ : ∀ j, ∀ᵐ y ∂μ, 0 ≤ f j y)
    (hbase : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal
      (w j x * ((D j x).det.re * (β (π x)).det.re)))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (hfull : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal
      (w j x * (fromBlocks (β (π x) + H j x) (B j x) (B j x)ᴴ (D j x)).det.re))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (f j y)))
    (hmass : Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal
      (w j x * ((D j x).det.re * (H j x - B j x * (D j x)⁻¹ * (B j x)ᴴ).trace.re)) ∂ν)
      l (𝓝 0)) :
    (∀ j, g ≤ᵐ[μ] f j) ∧ Tendsto (fun j ↦ eLpNorm (f j - g) 1 (μ.restrict K)) l (𝓝 0) := by
  obtain ⟨L,hL,hbound⟩ := exists_det_fromBlocks_sub_le_trace (Fin d) C
  let a (j : I) (x : X) := w j x * ((D j x).det.re * (β (π x)).det.re)
  let b (j : I) (x : X) := w j x *
    (fromBlocks (β (π x) + H j x) (B j x) (B j x)ᴴ (D j x)).det.re
  let m (j : I) (x : X) := w j x *
    ((D j x).det.re * (H j x - B j x * (D j x)⁻¹ * (B j x)ᴴ).trace.re)
  have h (j : I) : g ≤ᵐ[μ] f j ∧ eLpNorm (f j - g) 1 (μ.restrict K) ≤
      ENNReal.ofReal L * ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂ν := by
    have h₀ : ∀ᵐ x ∂ν, 0 ≤ a j x := by
      filter_upwards [hblock j] with x hx
      exact mul_nonneg hx.1 (mul_nonneg (Complex.nonneg_iff.mp hx.2.2.2.1.det_pos.le).1
        (Complex.nonneg_iff.mp hx.2.1.det_nonneg).1)
    have h₁ : ∀ᵐ x ∂ν, a j x ≤ b j x ∧ b j x - a j x ≤ L * m j x := by
      filter_upwards [hblock j] with x hx
      obtain ⟨hw,hA,hη,hD,ht⟩ := hx
      obtain ⟨hlo,hhi⟩ := hbound _ _ _ _ hA hη hD ht
      refine ⟨mul_le_mul_of_nonneg_left (sub_nonneg.mp hlo) hw, ?_⟩
      unfold a b m
      rw [← mul_sub, mul_left_comm L]
      exact mul_le_mul_of_nonneg_left hhi hw
    obtain ⟨hle,heq⟩ := ae_le_and_eLpNorm_sub_eq_of_map_withDensity
      hπ (hm j) h₀ (h₁.mono fun _ hx ↦ hx.1) hg (hf j) hg₀ (hf₀ j) (hbase j) (hfull j)
    refine ⟨hle, ?_⟩
    rw [heq K hK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae h₁] with x hx
    rw [← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal hx.2
  refine ⟨fun j ↦ (h j).1, ?_⟩
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) hmass
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) (fun j ↦ (h j).2)

end LeanGeometry.Kahler
