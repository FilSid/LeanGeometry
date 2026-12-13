module

public import LeanGeometry.Ilmanen1995.FixedGaussianTestControl

/-! # One energy bound controls every observable endpoint in the window -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [SecondCountableTopology E] in
/-- Exact Fubini identification on a time window and a measurable
position cutoff. -/
public theorem lintegral_compProd_restrict_position (κ : Kernel ℝ M) [IsSFiniteKernel κ]
    {J : Set ℝ} (X : ℝ × M → E) (hX : Measurable X) {B : Set E} (hB : MeasurableSet B)
    (g : ℝ × M → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in X ⁻¹' B, g z ∂((volume.restrict J) ⊗ₘ κ)) =
      ∫⁻ s in J, ∫⁻ x in {x | X (s,x) ∈ B}, g (s,x) ∂(κ s) := by
  rw [← lintegral_indicator (hX hB), Measure.lintegral_compProd (hg.indicator (hX hB))]
  refine lintegral_congr fun s ↦ ?_
  have hBs : MeasurableSet {x | X (s,x) ∈ B} :=
    (hX.comp (measurable_const.prodMk measurable_id)) hB
  rw [← lintegral_indicator hBs]
  rfl

private theorem compProd_time_mono (κ : Kernel ℝ M) [IsSFiniteKernel κ]
    {V W : Set ℝ} (h : V ⊆ W) :
    (volume.restrict V) ⊗ₘ κ ≤ (volume.restrict W) ⊗ₘ κ := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.compProd_apply hs,Measure.compProd_apply hs]
  exact lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl

/-- A single compact space-time mass bound and squared-defect integral
control every pair of times in a closed clock window. The fixed smooth
test can have either sign. -/
public theorem exists_fixedGaussian_test_uniform_oscillation
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfS : HasCompactSupport f) :
    ∃ (ψ : E → ℝ) (A B R : ℝ), 0 ≤ A ∧ 0 ≤ B ∧ 0 < R ∧
      ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ (∀ x, fixedSurfaceGaussian x * ψ x = f x) ∧
      ∀ (κ : Kernel ℝ M) [IsSFiniteKernel κ] (X Z : ℝ × M → E)
        (_hX : Measurable X) (_hZ : Measurable Z) (a b : ℝ) (_hab : a ≤ b)
        (C : ℝ≥0) (_hArea : ∀ t ∈ Icc a b, κ t {x | X (t,x) ∈ Metric.ball 0 R} ≤ C),
        let obs (t : ℝ) := ∫ x, f (X (t,x)) ∂(κ t)
        let q (z : ℝ × M) := fixedSurfaceGaussian (X z) *
          (⟪gradient ψ (X z),Z z⟫_ℝ - ψ (X z) * ‖Z z‖ ^ 2)
        let energy := ∫⁻ t in Ioc a b, ∫⁻ x in {x | X (t,x) ∈ Metric.ball 0 R},
          ENNReal.ofReal (‖Z (t,x)‖^2) ∂(κ t)
        ContinuousOn obs (Icc a b) →
        (∀ t ∈ Ioo a b, HasDerivAt obs (∫ x, q (t,x) ∂(κ t)) t) →
        energy < (⊤ : ℝ≥0∞) →
        ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |obs u - obs v| ≤
          A * Real.sqrt ((C : ℝ) * (b-a) * energy.toReal) + B * energy.toReal := by
  obtain ⟨ψ,A,B,R,hA,hB,hR,hψ,hψS,hEq,hBound⟩ :=
    exists_fixedGaussian_test_oscillation_control (M := M) f hf hfS
  refine ⟨ψ,A,B,R,hA,hB,hR,hψ,hψS,hEq,?_⟩
  intro κ _ X Z hX hZ a b hab C hArea obs q energy hCont hDer hFin
  let K := X ⁻¹' Metric.ball 0 R
  let g (z : ℝ × M) := ENNReal.ofReal (‖Z z‖^2)
  have hg : Measurable g := (hZ.norm.pow_const _).ennreal_ofReal
  let ν := ((volume.restrict (Ioc a b)) ⊗ₘ κ).restrict K
  have hEn : (∫⁻ z, g z ∂ν) = energy :=
    lintegral_compProd_restrict_position κ X hX Metric.isOpen_ball.measurableSet g hg
  have hOrdered (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      |obs v - obs u| ≤ A * Real.sqrt ((C : ℝ) * (b-a) * energy.toReal) + B * energy.toReal := by
    let μ' := (volume.restrict (Ioc u v)) ⊗ₘ κ
    let ν' := μ'.restrict K
    have hM : μ' K ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b-a) := by
      rw [Measure.compProd_apply (hX Metric.isOpen_ball.measurableSet)]
      calc
        _ ≤ ∫⁻ _ in Ioc u v, (C : ℝ≥0∞) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro t ht
          exact hArea t ⟨hu.1.trans ht.1.le,ht.2.trans hv.2⟩
        _ ≤ _ := by
          rw [lintegral_const,Measure.restrict_apply_univ, Real.volume_Ioc]
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith [hu.1,hv.2]))
    have hMT : (C : ℝ≥0∞) * ENNReal.ofReal (b-a) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    have he : (∫⁻ z, g z ∂ν') ≤ energy := by
      rw [← hEn]
      exact lintegral_mono' (Measure.restrict_mono Subset.rfl
        (compProd_time_mono κ (Ioc_subset_Ioc hu.1 hv.2))) le_rfl
    have he' := he.trans_lt hFin
    have hM' : ν'.real univ ≤ (C : ℝ) * (b-a) := by
      rw [measureReal_def,Measure.restrict_apply_univ]
      simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using
        ENNReal.toReal_mono hMT.ne hM
    have hoo : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1 hv.2
    have hcc : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    refine (hBound κ X Z hX hZ u v huv (hCont.mono hcc) (fun t ht ↦ hDer t (hoo ht))
      (hM.trans_lt hMT) he').trans ?_
    have heR := ENNReal.toReal_mono hFin.ne he
    gcongr
  intro u hu v hv
  rcases le_total v u with hvu|huv
  · exact hOrdered v u hv hu hvu
  · rw [abs_sub_comm]
    exact hOrdered u v hu hv huv

end LeanGeometry.Ilmanen1995
