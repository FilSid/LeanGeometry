module

public import LeanGeometry.Ilmanen1995.RadialBandDensity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrating along radial bands

Ilmanen (1995), Lemma 12, p. 27. Use nonnegative integrals so that neither
finite mass nor integrability near the puncture needs to be assumed.
-/

namespace LeanGeometry.Ilmanen1995

open Set Function MeasureTheory Filter Topology
open scoped ContDiff ENNReal

local notation "Plane" => ℝ × ℝ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Plane → E} {q : E} {a R T : ℝ}

/-- One half-open period counts the seam exactly once. -/
public theorem radial_slice_lintegral_eq
    (hG : ContDiffOn ℝ 1 G (Ioo 0 R ×ˢ univ)) (hT : 0 < T) :
    (∫⁻ p in Ioo 0 R ×ˢ Ioc 0 T, coareaSliceDensity G (Ioo 0 R ×ˢ univ) p) =
    ∫⁻ s in Ioo 0 R, ENNReal.ofReal (∫ t in (0:ℝ)..T, ‖deriv (fun u ↦ G (s,u)) t‖) := by
  have ho : IsOpen (Ioo (0 : ℝ) R ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  rw [Measure.volume_eq_prod, setLIntegral_prod _
    (measurable_coareaSliceDensity ho hG).aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hc : Continuous (fun t ↦ ‖deriv (fun u ↦ G (s,u)) t‖) :=
    (continuous_angular_speed hG).comp
      ((continuous_const (y := (⟨s, hs⟩ : Ioo 0 R))).prodMk continuous_id)
  dsimp only
  rw [intervalIntegral.integral_of_le hT.le, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ fun _ ↦ norm_nonneg _)]
  apply lintegral_congr
  intro t
  have hp : (s,t) ∈ Ioo 0 R ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  rw [coareaSliceDensity, indicator_of_mem hp]
  exact congrArg (fun v ↦ ENNReal.ofReal ‖v‖)
    (deriv_prod_fixed_radius (p := (s,t))
      (hG.contDiffAt (ho.mem_nhds hp)).differentiableAt_one).symm

variable [FiniteDimensional ℝ E]

/-- The integrated angular speeds approximate the full Gram area. -/
public theorem radial_band_mass_bounds
    (hG : ContDiffOn ℝ 1 G (Ioo 0 R ×ˢ univ)) (hT : 0 < T) (ha : a^2 ≤ 1)
    (hi : ∀ p ∈ Ioo 0 R ×ˢ univ, Injective (fderiv ℝ G p))
    (hr : ∀ p ∈ Ioo 0 R ×ˢ univ, ‖G p - q‖ = p.1)
    (hn : ∀ p ∈ Ioo 0 R ×ˢ univ,
      ‖(fderiv ℝ G p).rangeᗮ.starProjection (G p - q)‖ ≤ a * p.1) :
    let M := ∫⁻ p in Ioo 0 R ×ˢ Ioc 0 T, coareaAreaDensity G (Ioo 0 R ×ˢ univ) p
    let L := ∫⁻ s in Ioo 0 R, ENNReal.ofReal (∫ t in (0:ℝ)..T, ‖deriv (fun u ↦ G (s,u)) t‖)
    ENNReal.ofReal (1-a^2) * M ≤ L ∧ L ≤ M := by
  let U := Ioo 0 R ×ˢ (univ : Set ℝ)
  have ho : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hh (p : Plane) (hp : p ∈ Ioo 0 R ×ˢ Ioc 0 T) :
      ENNReal.ofReal (1-a^2) * coareaAreaDensity G U p ≤ coareaSliceDensity G U p ∧
        coareaSliceDensity G U p ≤ coareaAreaDensity G U p := by
    have hu : p ∈ U := ⟨hp.1, mem_univ _⟩
    have hd := (hG.contDiffAt (ho.mem_nhds hu)).differentiableAt_one
    have hb := radial_band_density_bounds hd (hi p hu) hp.1.1
      ((ho.eventually_mem hu).mono hr) (hn p hu)
    rw [deriv_prod_fixed_radius hd] at hb
    rw [coareaAreaDensity, coareaSliceDensity, indicator_of_mem hu, indicator_of_mem hu,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr ha)]
    exact ⟨ENNReal.ofReal_le_ofReal hb.1, ENNReal.ofReal_le_ofReal hb.2⟩
  dsimp only
  rw [← radial_slice_lintegral_eq hG hT, ← lintegral_const_mul _
    (measurable_coareaAreaDensity ho hG)]
  exact ⟨setLIntegral_mono (measurable_coareaSliceDensity ho hG) (fun p hp ↦ (hh p hp).1),
    setLIntegral_mono (measurable_coareaAreaDensity ho hG) (fun p hp ↦ (hh p hp).2)⟩

private theorem radial_linear_lintegral (hR : 0 < R) {B : ℝ} (hb : 0 ≤ B) :
    (∫⁻ s in Ioo 0 R, ENNReal.ofReal (s*B)) = ENNReal.ofReal (R^2 / 2 * B) := by
  have hi : IntegrableOn (fun s ↦ s * B) (Ioo 0 R) volume :=
    (continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 R)] (fun s ↦ s * B) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs ↦ mul_nonneg hs.1.le hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_mul_const, integral_id]
  norm_num


variable {L : ℝ → ℝ} {δ : ℝ} {κ : ℕ}

/-- Integrate the circumference estimate with the same unsigned degree
on all radii. -/
public theorem radial_length_lintegral_bounds (hR : 0 < R) (hδ : δ ∈ Icc 0 1)
    (hl : ∀ s ∈ Ioo 0 R, |L s - s*(κ*(2*Real.pi))| ≤ δ*(s*(κ*(2*Real.pi)))) :
    let W := κ * Real.pi * R^2
    ENNReal.ofReal ((1-δ)*W) ≤ (∫⁻ s in Ioo 0 R, ENNReal.ofReal (L s)) ∧
      (∫⁻ s in Ioo 0 R, ENNReal.ofReal (L s)) ≤ ENNReal.ofReal ((1+δ)*W) := by
  have hb (c : ℝ) (hc : 0 ≤ c) :
      (∫⁻ s in Ioo 0 R, ENNReal.ofReal (s * (c * (κ*(2*Real.pi))))) =
      ENNReal.ofReal (c * (κ * Real.pi * R^2)) := by
    rw [radial_linear_lintegral hR (by positivity)]
    congr 1
    ring
  dsimp only
  rw [← hb (1-δ) (sub_nonneg.mpr hδ.2), ← hb (1+δ) (add_nonneg zero_le_one hδ.1)]
  constructor <;> apply setLIntegral_mono' measurableSet_Ioo <;> intro s hs <;>
    apply ENNReal.ofReal_le_ofReal <;> linarith only [abs_le.mp (hl s hs)]

/-- Convert the two nonnegative integral comparisons into a real mass
error bound, proving finiteness in the process. -/
public theorem radial_mass_error_of_bounds {M N : ℝ≥0∞} {W : ℝ}
    (ha : a^2 ≤ 1/2) (hδ : δ ∈ Icc 0 1) (hw : 0 ≤ W)
    (hMN : ENNReal.ofReal (1-a^2) * M ≤ N ∧ N ≤ M)
    (hN : ENNReal.ofReal ((1-δ)*W) ≤ N ∧ N ≤ ENNReal.ofReal ((1+δ)*W)) :
    M ≠ ⊤ ∧ |M.toReal - W| ≤ 2*(δ + a^2)*W := by
  have ha' : 0 < 1-a^2 := by linarith only [ha]
  have hu := hMN.1.trans hN.2
  have hf : M ≠ ⊤ := by
    intro hh
    rw [hh, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha').ne'] at hu
    exact ENNReal.ofReal_ne_top (top_unique hu)
  have hlo := ENNReal.toReal_mono hf (hN.1.trans hMN.2)
  rw [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hδ.2) hw)] at hlo
  have hd := hδ.1
  have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha'.le,
    ENNReal.toReal_ofReal (by positivity)] at hhi
  refine ⟨hf, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hlo, mul_nonneg (sq_nonneg a) hw, mul_nonneg hd hw]
  · apply le_of_mul_le_mul_left _ ha'
    linarith only [hhi, mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg
      (add_nonneg hd (sq_nonneg a)) hw)]

end LeanGeometry.Ilmanen1995
