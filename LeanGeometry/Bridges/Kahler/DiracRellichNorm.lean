module

public import LeanGeometry.Bridges.Kahler.DiracNorm
public import LeanGeometry.Bridges.Kahler.DiracVolume
public import Mathlib.Analysis.Matrix.PosDef
import LeanGeometry.Analysis.Matrix.CompactHermitianBounds
import LeanGeometry.LinearAlgebra.DiracExteriorDerivative
import LeanGeometry.LinearAlgebra.DiracExteriorPosDef

/-! # Local comparison of weighted and coordinate norms

On compact subsets of holomorphic charts, the weighted integrals of
positive Hermitian quadratic forms are comparable with the sum of the
ordinary `L²` coordinate norms. For polyvectors, the exterior powers of
the metric give these comparisons for the localized weighted norm.
-/

public section

noncomputable section

namespace LeanGeometry.Kahler

open KAWA LeanGeometry.Exterior MeasureTheory Matrix Set
open scoped ComplexOrder ContDiff Manifold Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Uniform bounds for a weighted integral whose chart expression is a continuous
positive definite quadratic form. -/
theorem IsPositiveForm.exists_chart_integral_bounds_of_posDef (hw : IsPositiveForm w)
    (f : FunR) (μ : Measure V) [μ.IsAddHaarMeasure] (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hKt : K ⊆ e.val.target)
    {ι : Type*} [Fintype ι] {A : V → Matrix ι ι ℂ}
    (hA : ContinuousOn A K) (hApos : ∀ z ∈ K, (A z).PosDef) :
    letI : MeasurableSpace X := borel X
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {v : V → ι → ℂ} {g : X → ℝ}, ContinuousOn v K → StronglyMeasurable g →
      (∀ z ∈ K, g (e.val.symm z) = (star (v z) ⬝ᵥ A z *ᵥ v z).re) →
      let s := ∑ i, ∫ z in K, ‖v z i‖ ^ 2 ∂μ
      let q := ∫ x in e.val ⁻¹' K ∩ e.val.source, g x ∂(hw.weightedVolume f)
      c * s ≤ q ∧ q ≤ C * s := by
  let ρ (z : V) := Real.exp (chartLogWeight w f e z)
  let A' (z : V) := ρ z • A z
  have hρ : ContinuousOn ρ K :=
    fun z hz ↦ ((hw.chartLogWeight_smooth f e (hKt hz)).exp.continuousAt).continuousWithinAt
  have hA' : ContinuousOn A' K := hρ.smul hA
  have hA'pos (z : V) (hz : z ∈ K) : (A' z).PosDef :=
    (hApos z hz).smul (Real.exp_pos _)
  obtain ⟨d, hd, hchart⟩ := hw.exists_setIntegral_weightedVolume_chart_model f μ
  obtain ⟨a, ha, b, hb, hbounds⟩ := hK.exists_pos_bounds_re_dotProduct_mulVec hA' hA'pos
  refine ⟨d * a, mul_pos hd ha, d * b, mul_pos hd hb, fun {v g} hv hg heq ↦ ?_⟩
  let S (z : V) := ∑ i, ‖v z i‖ ^ 2
  let Q (z : V) := (star (v z) ⬝ᵥ A' z *ᵥ v z).re
  have hQ (z : V) (hz : z ∈ K) : Q z = ρ z * g (e.val.symm z) := by
    rw [heq z hz]
    simp only [Q, A', Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hQcont : ContinuousOn Q K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Complex.continuous_re.comp
      (hv.domRestrict.star.dotProduct (hA'.domRestrict.matrix_mulVec hv.domRestrict))
  have hQI : IntegrableOn Q K μ := hQcont.integrableOn_compact hK
  have hvi (i : ι) : IntegrableOn (fun z ↦ ‖v z i‖ ^ 2) K μ :=
    (((continuous_apply i).comp_continuousOn hv).norm.pow 2).integrableOn_compact hK
  have hSI : IntegrableOn S K μ := integrable_finsetSum _ (fun i _ ↦ hvi i)
  have hsum : (∫ z in K, S z ∂μ) = ∑ i, ∫ z in K, ‖v z i‖ ^ 2 ∂μ :=
    integral_finsetSum _ (fun i _ ↦ hvi i)
  have hq : (∫ x in e.val ⁻¹' K ∩ e.val.source, g x ∂(hw.weightedVolume f)) =
      d * ∫ z in K, Q z ∂μ := by
    rw [(hchart e hK.measurableSet hKt hg).1]
    simp only [smul_eq_mul]
    exact congrArg (d * ·) (setIntegral_congr_fun hK.measurableSet (fun z hz ↦ (hQ z hz).symm))
  have hlo := setIntegral_mono_on (hSI.const_mul a) hQI hK.measurableSet
    (fun z hz ↦ (hbounds z hz (v z)).1)
  have hup := setIntegral_mono_on hQI (hSI.const_mul b) hK.measurableSet
    (fun z hz ↦ (hbounds z hz (v z)).2)
  rw [integral_const_mul, hsum] at hlo hup
  dsimp only
  rw [hq, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hlo hd.le, mul_le_mul_of_nonneg_left hup hd.le⟩

namespace PolySection

/-- The localized weighted polyvector pairing is bounded on both sides by
the sum of the squared `L²` norms of the chart coefficients. -/
theorem exists_setIntegral_pair_chart_bounds {hw : IsPositiveForm w} {f : FunR}
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (hKt : K ⊆ e.val.target) :
    letI : MeasurableSpace X := borel X
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : PolySection hw f,
      let s := ∑ I, ∫ z in K, ‖u.coeff e z I‖ ^ 2 ∂μ
      let q := ∫ x in e.val ⁻¹' K ∩ e.val.source, (u.pair u x).re ∂(hw.weightedVolume f)
      c * s ≤ q ∧ q ≤ C * s := by
  have hA : ContinuousOn (fun z ↦ lift (metricMatrix w e z)) K :=
    (contDiff_lift n).continuous.comp_continuousOn fun z hz ↦
      (metricMatrix_smooth w e (hKt hz)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, C, hC, hbounds⟩ := hw.exists_chart_integral_bounds_of_posDef f μ e hK hKt hA
    (fun z hz ↦ lift_posDef (hw.posDef e (hKt hz)))
  refine ⟨c, hc, C, hC, fun u ↦ hbounds ?_ ?_ ?_⟩
  · exact fun z hz ↦ (u.smooth e (hKt hz)).continuousAt.continuousWithinAt
  · exact (Complex.continuous_re.comp (u.pair_continuous u)).stronglyMeasurable
  · exact fun z hz ↦ congrArg Complex.re (u.pair_chart u e (hKt hz))

variable [CompactSpace X]

/-- A chart coefficient bound for the global weighted norm. If the pairing
vanishes off the chart subset, the same chart integral also bounds the norm above. -/
theorem exists_norm_chart_bounds {hw : IsPositiveForm w} {f : FunR}
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (hKt : K ⊆ e.val.target) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : PolySection hw f,
      let s := ∑ I, ∫ z in K, ‖u.coeff e z I‖ ^ 2 ∂μ
      c * s ≤ ‖u‖ ^ 2 ∧
      ((∀ x ∉ e.val ⁻¹' K ∩ e.val.source, (u.pair u x).re = 0) → ‖u‖ ^ 2 ≤ C * s) := by
  obtain ⟨c, hc, C, hC, hbounds⟩ := exists_setIntegral_pair_chart_bounds (hw := hw) (f := f)
    μ e hK hKt
  refine ⟨c, hc, C, hC, fun u ↦ ?_⟩
  dsimp only
  rw [u.norm_sq_eq_integral]
  refine ⟨(hbounds u).1.trans ?_, fun hs ↦ ?_⟩
  · exact setIntegral_le_integral (u.pair_integrable u).re (Filter.Eventually.of_forall u.pair_nonneg)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    exact (hbounds u).2

/-- Integrating the positive Hermitian pairing over a finite cover by compact
chart subsets bounds the global weighted norm by the sum of the coordinate
integrals over those subsets. -/
theorem exists_norm_sq_le_sum_chart_integrals {hw : IsPositiveForm w} {f : FunR}
    (μ : Measure V) [μ.IsAddHaarMeasure] {η : Type*} [Fintype η]
    (e : η → Chart n X) (K : η → Set V)
    (hK : ∀ i, IsCompact (K i)) (hKt : ∀ i, K i ⊆ (e i).val.target)
    (hcover : univ ⊆ ⋃ i, (e i).val.symm '' K i) :
    ∃ C > (0 : ℝ), ∀ u : PolySection hw f,
      ‖u‖ ^ 2 ≤ C * ∑ i, ∑ I, ∫ z in K i, ‖u.coeff (e i) z I‖ ^ 2 ∂μ := by
  classical
  let S (i : η) := (e i).val ⁻¹' K i ∩ (e i).val.source
  have hS (i : η) : S i = (e i).val.symm '' K i := by
    rw [(e i).val.symm_image_eq_source_inter_preimage (hKt i)]
    exact inter_comm _ _
  have hSm (i : η) : MeasurableSet (S i) := by
    rw [hS]
    exact ((hK i).image_of_continuousOn ((e i).val.continuousOn_symm.mono (hKt i))).measurableSet
  choose c hc C hC hbounds using fun i ↦
    exists_setIntegral_pair_chart_bounds (hw := hw) (f := f) μ (e i) (hK i) (hKt i)
  let C₀ := (∑ i, C i) + 1
  have hC₀ (i : η) : C i ≤ C₀ :=
    (Finset.single_le_sum (fun j _ ↦ (hC j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨C₀, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hC i).le) zero_lt_one,
    fun u ↦ ?_⟩
  let q (x : X) : ℝ := (u.pair u x).re
  have hqI : Integrable q (hw.weightedVolume f) := (u.pair_integrable u).re
  have hIq (i : η) : Integrable ((S i).indicator q) (hw.weightedVolume f) :=
    hqI.indicator (hSm i)
  have hle (x : X) : q x ≤ ∑ i, (S i).indicator q x := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover (mem_univ x))
    have hi' : x ∈ S i := (hS i).symm ▸ hi
    calc
      q x = (S i).indicator q x := (indicator_of_mem hi' _).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j : η ↦ (S j).indicator q x)
        (fun j _ ↦ by by_cases hj : x ∈ S j <;> simp [hj, show 0 ≤ q x from u.pair_nonneg x])
        (Finset.mem_univ i)
  calc
    ‖u‖ ^ 2 = ∫ x, q x ∂hw.weightedVolume f := u.norm_sq_eq_integral
    _ ≤ ∫ x, (∑ i, (S i).indicator q x) ∂hw.weightedVolume f :=
      integral_mono hqI (integrable_finsetSum _ fun i _ ↦ hIq i) hle
    _ = ∑ i, ∫ x in S i, q x ∂hw.weightedVolume f := by
      rw [integral_finsetSum _ (fun i _ ↦ hIq i)]
      exact Finset.sum_congr rfl fun i _ ↦ integral_indicator (hSm i)
    _ ≤ ∑ i, C₀ * ∑ I, ∫ z in K i, ‖u.coeff (e i) z I‖ ^ 2 ∂μ :=
      Finset.sum_le_sum fun i _ ↦ ((hbounds i u).2).trans
        (mul_le_mul_of_nonneg_right (hC₀ i)
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

end PolySection
end LeanGeometry.Kahler
