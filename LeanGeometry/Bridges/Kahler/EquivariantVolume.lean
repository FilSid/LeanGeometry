module

public import LeanGeometry.Bridges.Kahler.EquivariantVolumeLocal
import LeanGeometry.Analysis.TransitionBound
import LeanGeometry.Geometry.Kahler.GradientComposition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # Tilted Kähler volume along an exact variation

Pass from compactly supported tests to total mass by using cutoffs of a
proper potential. A uniform gradient flux bound controls the derivative
of the cutoff integrals, and the endpoint integrals converge by domination.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set Real Function
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
    riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

omit [SigmaCompactSpace X] in
private theorem exists_common_cutoffs (F : FunR) (hF : ∀ R : ℝ, IsCompact {x | F x ≤ R}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ (χ : FunR) (δ : X → ℝ),
      HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, F x ≤ R → χ x = 1) ∧
      (∀ x, 0 ≤ δ x ∧ δ x ≤ C / R) ∧
      ∀ (a : ↥(closedForms n X)) (ha : IsPositiveForm a) (p : FunR) x,
        ha.gradientPair χ p x = -δ x * ha.gradientPair F p x := by
  obtain ⟨C,hC,hb⟩ := exists_deriv_smoothTransition_bound
  refine ⟨C,hC,fun R hR ↦ ?_⟩
  let g := fun s : ℝ ↦ smoothTransition (2 - s / R)
  have ht : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff (n := ⊤)
  have hg : ContDiff ℝ ∞ g := ht.comp (contDiff_const.sub (contDiff_id.div_const R))
  let χ : FunR := ⟨g ∘ F, hg.comp_contMDiff F.contMDiff⟩
  let δ := fun x ↦ deriv smoothTransition (2 - F x / R) / R
  refine ⟨χ,δ,?_,fun _ ↦ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (hF (2 * R))
    intro x hx
    by_contra h
    exact hx (smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((le_div_iff₀ hR).mpr (le_of_not_ge h))))
  · intro x hx
    have h := (div_le_iff₀ hR).mpr (show F x ≤ 1 * R by simpa using hx)
    exact smoothTransition.one_of_one_le (by linarith only [h])
  · intro x
    exact ⟨div_nonneg (hb _).1 hR.le, div_le_div_of_nonneg_right (hb _).2 hR.le⟩
  · intro a ha p x
    have hd : HasDerivAt g (-δ x) (F x) := by
      have h := (ht.differentiable (by simp) (2 - F x / R)).hasDerivAt
      simpa only [g,δ,Function.comp_def,mul_neg,← mul_div_assoc,mul_one] using
        h.comp (F x) (((hasDerivAt_id' (F x)).div_const R).const_sub 2)
    exact ha.gradientPair_comp_left F p χ (EventuallyEq.refl _ _) hd

/-- A tilted volume is constant along an exact affine change of positive forms
when the weight variation is half the Hamiltonian derivative of the primitive.
A proper cutoff potential and its first weighted moment control the flux. -/
theorem integral_tilted_volume_eq (hw : IsPositiveForm w) (b : ↥(closedForms n X))
    (H D p F : FunR) {u v M K : ℝ} (hv : 0 ≤ v) (hK : 0 ≤ K)
    (hF : ∀ R : ℝ, IsCompact {x | F x ≤ R})
    (hF₀ : ∀ x, 0 ≤ F x)
    (hi₀ : Integrable (fun x ↦ Real.exp (-u * F x)) μ(w,hw))
    (hi₁ : Integrable (fun x ↦ F x * Real.exp (-u * F x)) μ(w,hw))
    (hp : ∀ t ∈ Icc 0 v, IsPositiveForm (b + t • ddC n X p))
    (hh : ∀ t (ht : t ∈ Icc 0 v) x, (hp t ht).gradientPair (H + t • D) p x = 2 * D x)
    (hf : ∀ t ∈ Icc 0 v, ∀ x, u * F x ≤ H x + t * D x)
    (hd : ∀ t ∈ Icc 0 v, ∀ x, mixedDensity w (fun _ ↦ b + t • ddC n X p) x ≤ M)
    (hg : ∀ t (ht : t ∈ Icc 0 v) x, |(hp t ht).gradientPair F p x| ≤ K * F x) :
    let S (s : ℝ) (x : X) := Real.exp (-(H x + s * D x)) *
      mixedDensity w (fun _ ↦ b + s • ddC n X p) x
    (∫ x, S v x ∂μ(w,hw)) = ∫ x, S 0 x ∂μ(w,hw) := by
  intro S
  rcases hv.eq_or_lt with rfl | hv
  · rfl
  let μ := μ(w,hw)
  have hS (t : ℝ) : Continuous (S t) :=
    (H.contMDiff.continuous.add (continuous_const.mul D.contMDiff.continuous)).neg.rexp.mul
      (hw.mixedDensity_continuous _)
  have hSb (t : ℝ) (ht : t ∈ Icc 0 v) (x : X) : 0 ≤ S t x ∧ S t x ≤ M * Real.exp (-u * F x) := by
    have h₀ := hw.mixedDensity_nonneg (fun _ ↦ b + t • ddC n X p)
      (fun _ e z hz ↦ ((hp t ht).posDef e hz).posSemidef) x
    refine ⟨mul_nonneg (Real.exp_pos _).le h₀,?_⟩
    rw [mul_comm M]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hf t ht x])) (hd t ht x) h₀
      (Real.exp_pos _).le
  obtain ⟨C,hC,hχ⟩ := exists_common_cutoffs F hF
  choose χ δ hc hb h₁ hδ hpχ using fun j : ℕ ↦ hχ (j + 1) (by positivity)
  let I (j : ℕ) (t : ℝ) := ∫ x, χ j x * S t x ∂μ
  have hi (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 v) :
      HasDerivAt (I j) (-(∫ x, (hp t ht).gradientPair (χ j) p x * S t x ∂μ) / 2) t :=
    hw.hasDerivAt_tilted_volume_test b H D p _ (hc j) t (hp t ht) (hh t ht)
  have hD (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 v) :
      |-(∫ x, (hp t ht).gradientPair (χ j) p x * S t x ∂μ) / 2| ≤
        ((C * K * M) / (j + 1 : ℝ)) * (∫ x, F x * Real.exp (-u * F x) ∂μ) / 2 := by
    let R : ℝ := (j + 1 : ℝ)
    let c := C * K * M / R
    let g := fun x ↦ (hp t ht).gradientPair (χ j) p x * S t x
    have hb' (x : X) : ‖g x‖ ≤ c * (F x * Real.exp (-u * F x)) := by
      rw [Real.norm_eq_abs, show g x = _ from (congrArg (· * S t x) (hpχ j _ (hp t ht) p x)),
        abs_mul, abs_mul, abs_neg, abs_of_nonneg (hδ j x).1, abs_of_nonneg (hSb t ht x).1]
      refine (mul_le_mul (mul_le_mul (hδ j x).2 (hg t ht x) (abs_nonneg _)
        (div_nonneg hC (by positivity))) (hSb t ht x).2 (hSb t ht x).1 ?_).trans_eq ?_
      · exact mul_nonneg (div_nonneg hC (by positivity)) (mul_nonneg hK (hF₀ x))
      · change C / R * (K * F x) * (M * rexp (-u * F x)) = _
        unfold c
        ring
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← integral_const_mul]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (hi₁.const_mul c)
      (.of_forall hb')
  have hz (j : ℕ) : |I j v - I j 0| ≤ v *
       (((C * K * M) / (j + 1 : ℝ)) * (∫ x, F x * Real.exp (-u * F x) ∂μ) / 2) := by
    let P (t : ℝ) := if ht : t ∈ Icc 0 v then
      -(∫ x, (hp t ht).gradientPair (χ j) p x * S t x ∂μ) / 2 else 0
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (I j) P hv
      (fun t ht ↦ (hi j t ht).continuousAt.continuousWithinAt) (fun t ht ↦ by
        rw [show P t = _ from dite_eq_left (Ioo_subset_Icc_self ht)]
        exact hi j t (Ioo_subset_Icc_self ht))
    simp only [sub_zero, P, dite_eq_left (Ioo_subset_Icc_self ht)] at he
    have htbound := hD j t (Ioo_subset_Icc_self ht)
    rw [he, abs_div, abs_of_pos hv] at htbound
    rw [mul_comm v, ← div_le_iff₀ hv]
    exact htbound
  have htI (t : ℝ) (ht : t ∈ Icc 0 v) : Tendsto (fun j ↦ I j t) atTop (𝓝 (∫ x, S t x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ M * Real.exp (-u * F x))
    · exact .of_forall fun j ↦ ((χ j).contMDiff.continuous.mul (hS t)).aestronglyMeasurable
    · exact .of_forall fun j ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb j x).1 (hSb t ht x).1)]
        exact (mul_le_of_le_one_left (hSb t ht x).1 (hb j x).2).trans (hSb t ht x).2
    · exact hi₀.const_mul M
    · apply Eventually.of_forall
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F x))] with j hj
      rw [h₁ j x (hj.trans (le_add_of_nonneg_right zero_le_one)), one_mul]
  have hzero : Tendsto (fun j : ℕ ↦ v *
       (((C * K * M) / (j + 1 : ℝ)) * (∫ x, F x * Real.exp (-u * F x) ∂μ) / 2)) atTop (𝓝 0) := by
    have hT : Tendsto (fun j : ℕ ↦ (j + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa only [zero_mul, zero_div, mul_zero] using
      (((tendsto_const_nhds (x := C * K * M)).div_atTop hT).mul_const
        (∫ x, F x * Real.exp (-u * F x) ∂μ)).div_const 2 |>.const_mul v
  have he := le_of_tendsto_of_tendsto'
    (((htI v ⟨hv.le,le_rfl⟩).sub (htI 0 ⟨le_rfl,hv.le⟩)).abs) hzero hz
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))

end LeanGeometry.Kahler.IsPositiveForm
