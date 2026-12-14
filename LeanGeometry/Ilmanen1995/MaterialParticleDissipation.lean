module

public import LeanGeometry.Ilmanen1995.ParticleGaussianDissipation
public import LeanGeometry.Ilmanen1995.MaterialMeasureKernel
import all LeanGeometry.Ilmanen1995.GlobalCoarea
import Mathlib.MeasureTheory.Integral.Prod

/-! # Spacetime dissipation without a compact material support

Refine the material chart cover once, independently of time. Tonelli
then integrates a pointwise estimate without differentiating an integral
over a noncompact surface or assuming any uniform bound at positive times.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

/-- Integrate a particle estimate in a countable material atlas. The two
time slices and every intermediate density use the same disjoint
refinement, so there is no ambient injectivity requirement. Keeping the
two running terms separate permits a positive normalization derivative
without subtracting possibly infinite integrals. -/
private theorem lintegral_particle_balance
    {M : Type*} [MeasurableSpace M] {a b : ℝ} (hab : a ≤ b)
    (μ : ℝ → Measure M) (U : ℕ → Set M) (hU : ∀ i, MeasurableSet (U i))
    (hCover : ⋃ i, U i = univ) (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (d : ℕ → ℝ × Plane → ℝ≥0∞) (hd : ∀ i, Measurable (d i))
    (hμ : ∀ s ∈ Icc a b, ∀ i, (μ s).restrict (U i) =
      (volume.withDensity (fun z ↦ d i (s,z))).map (p i))
    (w g h : ℝ × M → ℝ≥0∞) (hw : Measurable w) (hg : Measurable g) (hh : Measurable h)
    (hPoint : ∀ i z, w (b,p i z) * d i (b,z) +
      (∫⁻ s in Ioc a b, g (s,p i z) * d i (s,z)) ≤ w (a,p i z) * d i (a,z) +
        (∫⁻ s in Ioc a b, h (s,p i z) * d i (s,z))) :
    (∫⁻ x, w (b,x) ∂μ b) + (∫⁻ s in Ioc a b, ∫⁻ x, g (s,x) ∂μ s) ≤
      (∫⁻ x, w (a,x) ∂μ a) + (∫⁻ s in Ioc a b, ∫⁻ x, h (s,x) ∂μ s) := by
  let P := disjointed U
  have hP (i : ℕ) : MeasurableSet (P i) := MeasurableSet.disjointed hU i
  let L (v : ℝ × M → ℝ≥0∞) (i : ℕ) (q : ℝ × Plane) :=
    (P i).indicator (fun x ↦ v (q.1,x)) (p i q.2) * d i q
  have hL {v : ℝ × M → ℝ≥0∞} (hv : Measurable v) (i : ℕ) : Measurable (L v i) := by
    have he : L v i = ((fun q : ℝ × Plane ↦ p i q.2) ⁻¹' P i).indicator
        (fun q ↦ v (q.1,p i q.2)) * d i := by
      funext q
      by_cases hz : p i q.2 ∈ P i <;> simp [L, hz]
    rw [he]
    exact ((hv.comp (measurable_fst.prodMk ((hp i).comp measurable_snd))).indicator
      (((hp i).comp measurable_snd) (hP i))).mul (hd i)
  have hSum {v : ℝ × M → ℝ≥0∞} (hv : Measurable v) (s : ℝ) (hs : s ∈ Icc a b) :
      (∫⁻ x, v (s,x) ∂μ s) = ∑' i, ∫⁻ z, L v i (s,z) := by
    have hc : ⋃ i, P i = univ := (iUnion_disjointed (f := U)).trans hCover
    calc
      _ = ∫⁻ x in ⋃ i, P i, v (s,x) ∂μ s := by rw [hc, Measure.restrict_univ]
      _ = _ := by
        rw [lintegral_iUnion hP (disjoint_disjointed U)]
        exact tsum_congr fun i ↦ lintegral_chart_restrict (hP i) (disjointed_subset U i)
          (hp i) ((hd i).comp measurable_prodMk_left) (hμ s hs i)
          (hv.comp measurable_prodMk_left)
  have hTime {v : ℝ × M → ℝ≥0∞} (hv : Measurable v) :
      (∫⁻ s in Ioc a b, ∫⁻ x, v (s,x) ∂μ s) =
      ∑' i, ∫⁻ z, ∫⁻ s in Ioc a b, L v i (s,z) := by
    refine (setLIntegral_congr_fun measurableSet_Ioc
      (fun s hs ↦ hSum hv s (Ioc_subset_Icc_self hs))).trans ?_
    rw [lintegral_tsum (f := fun i s ↦ ∫⁻ z, L v i (s,z))
      (fun i ↦ (hL hv i).lintegral_prod_right'.aemeasurable)]
    exact tsum_congr fun i ↦ lintegral_lintegral_swap (hL hv i).aemeasurable
  rw [hTime hg, hTime hh, hSum hw b (right_mem_Icc.mpr hab),
    hSum hw a (left_mem_Icc.mpr hab), ← tsum_add, ← tsum_add]
  apply tsum_le_tsum
  intro i
  have hWi (t : ℝ) : Measurable (fun z ↦ L w i (t,z)) := (hL hw i).comp measurable_prodMk_left
  dsimp only
  rw [← lintegral_add_left (hWi b), ← lintegral_add_left (hWi a)]
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : p i z ∈ P i
  · simpa only [L, indicator_of_mem hz] using hPoint i z
  · simp [L, hz]

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Disintegrate the actual Gram area using the same chart refinement at both
endpoints and in both running integrals. -/
private theorem lintegral_gram_balance
    {a b : ℝ} {I : Set ℝ} (hI : IsOpen I) (hab : a ≤ b) (hSub : Icc a b ⊆ I)
    (c : ℕ → OpenPartialHomeomorph M Plane) (hc : ⋃ i, (c i).source = univ)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i)) (F : ℝ × M → E)
    (hF : ∀ i, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p i z.2)) (I ×ˢ (c i).target))
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Icc a b, ∀ i, (μ s).restrict (c i).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p i z)) (c i).target)).map (p i))
    (w g h : ℝ × M → ℝ≥0∞) (hw : Measurable w) (hg : Measurable g) (hh : Measurable h)
    (hPoint : ∀ i z, z ∈ (c i).target →
      let Y (q : ℝ × Plane) := F (q.1,p i q.2)
      let J (s : ℝ) := ENNReal.ofReal (Real.sqrt (chartMetric Y frame (s,z)).det)
      w (b,p i z) * J b + (∫⁻ s in Ioc a b, g (s,p i z) * J s) ≤
        w (a,p i z) * J a + (∫⁻ s in Ioc a b, h (s,p i z) * J s)) :
    (∫⁻ x, w (b,x) ∂μ b) + (∫⁻ s in Ioc a b, ∫⁻ x, g (s,x) ∂μ s) ≤
      (∫⁻ x, w (a,x) ∂μ a) + (∫⁻ s in Ioc a b, ∫⁻ x, h (s,x) ∂μ s) := by
  let Y (i : ℕ) (q : ℝ × Plane) := F (q.1,p i q.2)
  let J (i : ℕ) (q : ℝ × Plane) := Real.sqrt (chartMetric (Y i) frame q).det
  let d (i : ℕ) := (I ×ˢ (c i).target).indicator (fun q ↦ ENNReal.ofReal (J i q))
  have hD (i : ℕ) : Measurable (d i) :=
    measurable_spacetime_surfaceDensity (hI.prod (c i).open_target)
      ((hF i).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have hA (s : ℝ) (hs : s ∈ Icc a b) (i : ℕ) :
      (μ s).restrict (c i).source = (volume.withDensity (fun z ↦ d i (s,z))).map (p i) := by
    rw [hμ s hs i]
    congr 2
    funext z
    by_cases hz : z ∈ (c i).target
    · have hsz : (s,z) ∈ I ×ˢ (c i).target := ⟨hSub hs, hz⟩
      have hY : DifferentiableAt ℝ (Y i) (s,z) :=
        ((hF i).differentiableOn (by norm_num)).differentiableAt
          ((hI.prod (c i).open_target).mem_nhds hsz)
      simp only [d, J, coareaAreaDensity, indicator_of_mem hsz, indicator_of_mem hz,
        chartArea_eq_surfaceDensity_spatial_slice frame hY]
      rfl
    · simp only [d, coareaAreaDensity, indicator_of_notMem hz,
        indicator_of_notMem (fun (h : (s,z) ∈ I ×ˢ (c i).target) ↦ hz h.2)]
  refine lintegral_particle_balance hab μ (fun i ↦ (c i).source)
    (fun i ↦ (c i).open_source.measurableSet) hc p hp d hD hA w g h hw hg hh ?_
  intro i z
  by_cases hz : z ∈ (c i).target
  case neg =>
    have hd (u : ℝ) : d i (u,z) = 0 := indicator_of_notMem
      (fun (h : (u,z) ∈ I ×ˢ (c i).target) ↦ hz h.2) _
    simp only [hd, mul_zero, lintegral_zero, zero_add, le_refl]
  have hd (s : ℝ) (hs : s ∈ Icc a b) : d i (s,z) = ENNReal.ofReal (J i (s,z)) :=
    indicator_of_mem (show (s,z) ∈ I ×ˢ (c i).target from ⟨hSub hs,hz⟩) _
  have he (v : ℝ × M → ℝ≥0∞) :
      (∫⁻ s in Ioc a b, v (s,p i z) * d i (s,z)) =
        ∫⁻ s in Ioc a b, v (s,p i z) * ENNReal.ofReal (J i (s,z)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      congrArg _ (hd s (Ioc_subset_Icc_self hs))
  rw [he g,he h,hd b (right_mem_Icc.mpr hab),hd a (left_mem_Icc.mpr hab)]
  exact hPoint i z hz

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 700000 in
/-- The unnormalized Gaussian mass and half the weighted velocity
dissipation are bounded by the initial mass. The velocity in each
chart is the mean curvature vector. No properness of the track, or
even of a single slice, is used. -/
public theorem material_particle_gaussian_dissipation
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
    (y : E) :
    (∫⁻ x, ENNReal.ofReal (backwardGaussian 0 T (F (b,x)-y) b) ∂μ b) +
      (∫⁻ s in Ioc a b, ∫⁻ x,
        ENNReal.ofReal (backwardGaussian 0 T (F (s,x)-y) s * ‖V (s,x)‖ ^ 2 / 2) ∂μ s) ≤
        ∫⁻ x, ENNReal.ofReal (backwardGaussian 0 T (F (a,x)-y) a) ∂μ a := by
  let Y (i : ℕ) (q : ℝ × Plane) := F (q.1,p i q.2)
  let J (i : ℕ) (q : ℝ × Plane) := Real.sqrt (chartMetric (Y i) frame q).det
  let W (q : ℝ × M) := backwardGaussian 0 T (F q - y) q.1
  let L (q : ℝ × M) := W q * ‖V q‖^2 / 2
  have hW : Measurable W := by
    simp only [W, backwardGaussian, Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, one_mul]
    fun_prop
  have hL : Measurable L := by unfold L; fun_prop
  refine (lintegral_gram_balance hI hab hSub c hc p hp F hF μ hμ
    (fun q ↦ ENNReal.ofReal (W q)) (fun q ↦ ENNReal.ofReal (L q))
    (fun _ ↦ 0) hW.ennreal_ofReal hL.ennreal_ofReal measurable_const ?_).trans_eq (by simp [W])
  intro i z hz
  simp only [zero_mul, lintegral_zero, add_zero]
  have hw (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ W (s,p i z) :=
    (backwardGaussian_pos 0 (hs.2.trans_lt hb) _).le
  let E₁ (s : ℝ) := W (s,p i z) * J i (s,z)
  let E₂ (s : ℝ) := E₁ s * ‖fderiv ℝ (Y i) (s,z) (1,0)‖ ^ 2 / 2
  have hE₁ (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ E₁ s :=
    mul_nonneg (hw s hs) (Real.sqrt_nonneg _)
  have hE₂ : 0 ≤ᵐ[volume.restrict (Ioc a b)] E₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact div_nonneg (mul_nonneg (hE₁ _ (Ioc_subset_Icc_self hs)) (sq_nonneg _)) (by norm_num)
  have hPart : IntegrableOn E₂ (Ioc a b) ∧ E₁ b + (∫ s in Ioc a b, E₂ s) ≤ E₁ a :=
    chart_particle_gaussian_dissipation frame y hI (c i).open_target hab hb hSub (hF i) (hImm i)
      (fun q hq ↦ (hV i q hq).symm.trans (hFlow i q hq)) hz
  have heq (s : ℝ) (hs : s ∈ Icc a b) :
      ENNReal.ofReal (W (s,p i z)) * ENNReal.ofReal (J i (s,z)) = ENNReal.ofReal (E₁ s) := by
    dsimp only [E₁]
    rw [ENNReal.ofReal_mul (hw s hs)]
  have hgeq (s : ℝ) (hs : s ∈ Ioc a b) :
      ENNReal.ofReal (L (s,p i z)) * ENNReal.ofReal (J i (s,z)) = ENNReal.ofReal (E₂ s) := by
    have hs' := Ioc_subset_Icc_self hs
    have hv : V (s,p i z) = fderiv ℝ (Y i) (s,z) (1,0) := hV i (s,z) ⟨hs',hz⟩
    have hn : 0 ≤ L (s,p i z) :=
      div_nonneg (mul_nonneg (hw s hs') (sq_nonneg _)) (by norm_num)
    rw [← ENNReal.ofReal_mul hn]
    congr 1
    dsimp only [L,E₂,E₁]
    rw [hv]
    ring
  rw [heq b (right_mem_Icc.mpr hab), heq a (left_mem_Icc.mpr hab),
    setLIntegral_congr_fun measurableSet_Ioc hgeq,
    ← ofReal_integral_eq_lintegral_ofReal hPart.1 hE₂,
    ← ENNReal.ofReal_add (hE₁ b (right_mem_Icc.mpr hab)) (integral_nonneg_of_ae hE₂)]
  exact ENNReal.ofReal_le_ofReal hPart.2

end LeanGeometry.Ilmanen1995
