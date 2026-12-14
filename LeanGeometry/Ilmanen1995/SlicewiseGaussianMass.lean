module

import all LeanGeometry.Ilmanen1995.NormalizedParticleBalance
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import LeanGeometry.Ilmanen1995.MaterialParticleDissipation
import LeanGeometry.Ilmanen1995.ParticleGaussianBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Normalized Gaussian mass from slicewise properness

For a fixed pole beyond the window, the unnormalized inequality controls
the positive time integral in the normalized balance. The first variation
is used on each slice separately. No uniform localization in material
space, curvature bounds at infinity or integrability of the loss are used.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]

private theorem lintegral_backwardGaussian_two_eq_normalized
    (μ : Measure M) (X : M → E) (T s : ℝ) :
    (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (X x) s) ∂μ) =
      ENNReal.ofReal (4 * Real.pi * (T-s))⁻¹ *
        ∫⁻ x, ENNReal.ofReal (backwardGaussian 0 T (X x) s) ∂μ := by
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  have e (z : E) : backwardGaussian 2 T z s =
      (4 * Real.pi * (T-s))⁻¹ * backwardGaussian 0 T z s := by
    simp only [backwardGaussian, hdim, Real.rpow_neg_one, Nat.cast_zero, zero_div,
      neg_zero, Real.rpow_zero, one_mul]
  have hp (z : E) : 0 ≤ backwardGaussian 0 T z s := by
    simp only [backwardGaussian, Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, one_mul]
    exact (Real.exp_pos _).le
  simp_rw [e, ENNReal.ofReal_mul' (hp _)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem lintegral_backwardGaussian_zero_le_of_two
    (μ : Measure M) (X : M → E) {T s D : ℝ} (hs : s < T)
    (h : (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (X x) s) ∂μ) ≤ ENNReal.ofReal D) :
    (∫⁻ x, ENNReal.ofReal (backwardGaussian 0 T (X x) s) ∂μ) ≤
      ENNReal.ofReal (4 * Real.pi * (T-s) * D) := by
  rw [lintegral_backwardGaussian_two_eq_normalized] at h
  have hc : 0 < 4 * Real.pi * (T-s) := mul_pos (by positivity) (sub_pos.mpr hs)
  rw [ENNReal.ofReal_mul hc.le]
  have h' := mul_le_mul_right h (ENNReal.ofReal (4 * Real.pi * (T-s)))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul] at h'

variable [TopologicalSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem gaussian_mass_le_of_proper_slices
    {a b T : ℝ} {I : Set ℝ} (hI : IsOpen I) (hab : a ≤ b) (hb : b < T) (hSub : Icc a b ⊆ I)
    (c : ℕ → OpenPartialHomeomorph M Plane) (hc : ⋃ i, (c i).source = univ)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (F V : ℝ × M → E) (hFM : Measurable F) (hVM : Measurable V)
    (hF : ∀ i, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p i z.2)) (I ×ˢ (c i).target))
    (hImm : ∀ i z, z ∈ I ×ˢ (c i).target →
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (fun q : ℝ × Plane ↦ F (q.1,p i q.2)) z (0,frame j)))
    (hV : ∀ i z, z ∈ Icc a b ×ˢ (c i).target →
      V (z.1,p i z.2) = fderiv ℝ (fun q : ℝ × Plane ↦ F (q.1,p i q.2)) z (1,0))
    (hFlow : ∀ i z, z ∈ Icc a b ×ˢ (c i).target →
      V (z.1,p i z.2) = chartMeanCurvatureVector (fun v ↦ F (z.1,p i v)) frame z.2)
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Icc a b, ∀ i, (μ s).restrict (c i).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p i z)) (c i).target)).map (p i))
    (hSlices : ∀ s ∈ Icc a b, ∃ S : ProperImmersedSurfaceSlice M E,
      S.position = (fun x ↦ F (s,x)) ∧ S.meanCurvature = (fun x ↦ V (s,x)) ∧ S.area = μ s)
    (y : E) {D : ℝ}
    (hZ : (∫⁻ x, ENNReal.ofReal (backwardGaussian 0 T (F (a,x)-y) a) ∂μ a) ≤
      ENNReal.ofReal (4 * Real.pi * (T-a) * D)) :
    (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (b,x)-y) b) ∂μ b) ≤ ENNReal.ofReal D := by
  let X (s : ℝ) (x : M) := F (s,x)-y
  let W (s : ℝ) (x : M) := backwardGaussian 2 T (X s x) s
  let B (s : ℝ) := ∫⁻ x, ENNReal.ofReal (W s x / (T-s)) ∂μ s
  let L (s : ℝ) := ∫⁻ x, ENNReal.ofReal
    (W s x * gaussianParticleLoss (T-s) (X s x) (V (s,x))) ∂μ s
  let C := 4 * Real.pi * (T-a)
  let K := (T-b)⁻¹ * ((4 * Real.pi * (T-b))⁻¹ * (C*D))
  have ha := hab.trans_lt hb
  have hC : 0 < C := mul_pos (by positivity) (sub_pos.mpr ha)
  have hτ := sub_pos.mpr hb
  have hA : (∫⁻ x, ENNReal.ofReal (W a x) ∂μ a) ≤ ENNReal.ofReal D := by
    dsimp only [W]
    rw [lintegral_backwardGaussian_two_eq_normalized]
    refine (mul_le_mul_right hZ _).trans_eq ?_
    change ENNReal.ofReal C⁻¹ * ENNReal.ofReal (C*D) = _
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le),inv_mul_cancel_left₀ hC.ne']
  have hB (s : ℝ) (hs : s ∈ Icc a b) : B s ≤ ENNReal.ofReal K := by
    have hh : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have ht : T-b ≤ T-s := sub_le_sub_left hs.2 _
    have hmass : (∫⁻ x, ENNReal.ofReal (backwardGaussian 0 T (X s x) s) ∂μ s) ≤
        ENNReal.ofReal (C*D) := by
      refine (le_add_right le_rfl).trans ((material_particle_gaussian_dissipation
        hI hs.1 (hs.2.trans_lt hb) (hh.trans hSub) c hc p hp F V hFM hVM hF hImm
        (fun i q hq ↦ hV i q ⟨hh hq.1,hq.2⟩) (fun i q hq ↦ hFlow i q ⟨hh hq.1,hq.2⟩)
        μ (fun u hu ↦ hμ u (hh hu)) y).trans hZ)
    have hts := hτ.trans_le ht
    have hw : 0 < 4 * Real.pi * (T-b) := by positivity
    have hden : 4 * Real.pi * (T-b) ≤ 4 * Real.pi * (T-s) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    dsimp only [B,W,K]
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hts.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_backwardGaussian_two_eq_normalized,
      ENNReal.ofReal_mul (inv_nonneg.mpr hτ.le), ENNReal.ofReal_mul (inv_nonneg.mpr hw.le)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by simpa using one_div_le_one_div_of_le hτ ht)) <|
      mul_le_mul' (ENNReal.ofReal_le_ofReal (by simpa using one_div_le_one_div_of_le hw hden)) hmass
  have hrate : (∫⁻ s in Ioc a b, B s) ≤ ∫⁻ s in Ioc a b, L s := by
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    have h := Ioc_subset_Icc_self hs
    obtain ⟨S,hP,hH,hArea⟩ := hSlices s h
    have hi := (hB s h).trans_lt ENNReal.ofReal_lt_top
    have H := gaussian_normalization_le_particle_loss S y (hs.2.trans_lt hb)
    simp only [hP,hH,hArea] at H
    exact H hi
  have hfin : (∫⁻ s in Ioc a b, B s) ≠ ⊤ := by
    have hi : (∫⁻ s in Ioc a b, B s) ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal K :=
      setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hB s (Ioc_subset_Icc_self hs)
    apply (hi.trans_lt _).ne
    rw [setLIntegral_const,Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hbal := material_normalized_gaussian_balance hI hab hb hSub c hc p hp F V hFM hVM
    hF hImm hV hFlow μ hμ y
  exact ENNReal.le_of_add_le_add_right hfin
    ((add_le_add le_rfl hrate).trans (hbal.trans (add_le_add hA le_rfl)))

end LeanGeometry.Ilmanen1995
