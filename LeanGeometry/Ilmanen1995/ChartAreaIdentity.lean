module

public import LeanGeometry.Ilmanen1995.CountedConformalArea

/-! # The material area of an end in its own filled chart

The multiplicities are compared off the puncture. Neither the missing
parameter value nor the centre of the target ball affects area.
-/

namespace LeanGeometry.Ilmanen1995

open Set Function MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : X → E} {G : ℂ → E} {q : E} {R s : ℝ}

/-- Transfer equality of material and chart fibre counts to equality
of area with the integral of the squared conformal scale. -/
public theorem counted_area_eq_chart_integral
    (h0 : G (0:ℂ) = 0) (hG : ContDiffOn ℝ 1 G (ball 0 R))
    (hreg : ∀ z ∈ ball (0:ℂ) R \ {0}, G z ≠ 0 ∧ Injective (fderiv ℝ G z) ∧
      ‖fderiv ℝ G z 1‖ = ‖fderiv ℝ G z Complex.I‖ ∧
      ⟪fderiv ℝ G z 1, fderiv ℝ G z Complex.I⟫_ℝ = 0)
    (hcount : ∀ y ∈ ball q s \ {q},
      Nat.card ↥(g ⁻¹' {y}) = Nat.card ↥(ball (0:ℂ) R ∩ G ⁻¹' {y-q}) ∧
      (ball (0:ℂ) R ∩ G ⁻¹' {y-q}).Finite) :
    ((μHE[2] : Measure E).withDensity (fun y ↦ (Nat.card ↥(g ⁻¹' {y}) : ℝ≥0∞))).real (ball q s) =
      ∫ z in {z ∈ ball (0:ℂ) R | ‖G z‖ < s}, ‖fderiv ℝ G z‖^2 := by
  let T := {z ∈ ball (0:ℂ) R | ‖G z‖ < s}
  let S := T \ {0}
  let B := ball q s \ {q}
  let H := fun z ↦ G z + q
  have hT : IsOpen T := hG.continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hS : IsOpen S := hT.sdiff isClosed_singleton
  have hB : MeasurableSet B := measurableSet_ball.diff (measurableSet_singleton _)
  have hsub : S ⊆ ball 0 R \ {(0:ℂ)} := fun _ hz ↦ ⟨hz.1.1,hz.2⟩
  have hmaps : MapsTo H S B := by
    intro z hz
    constructor
    · rw [mem_ball,dist_eq_norm,show H z - q = G z by simp [H]]
      exact hz.1.2
    · exact fun h ↦ (hreg z (hsub hz)).1 (add_eq_right.mp (show G z + q = q from h))
  have heq (y : E) (hy : y ∈ B) :
      S ∩ H ⁻¹' {y} = ball (0:ℂ) R ∩ G ⁻¹' {y-q} := by
    ext z
    constructor
    · exact fun hz ↦ ⟨hz.1.1.1,eq_sub_iff_add_eq.mpr hz.2⟩
    · intro hz
      have hh : G z = y-q := hz.2
      refine ⟨⟨⟨hz.1,?_⟩,?_⟩,eq_sub_iff_add_eq.mp hh⟩
      · rw [hh,← dist_eq_norm]; exact hy.1
      · rintro (rfl : z = 0)
        exact hy.2 (sub_eq_zero.mp (hh.symm.trans h0))
  have hem (y : E) (hy : y ∉ B) : S ∩ H ⁻¹' {y} = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ hy ((show H z = y from hz.2) ▸ hmaps hz.1)
  have hf (y : E) : (S ∩ H ⁻¹' {y}).Finite := by
    by_cases hy : y ∈ B
    · rw [heq y hy]; exact (hcount y hy).2
    · rw [hem y hy]; exact finite_empty
  let m (y : E) := (Nat.card ↥(g ⁻¹' {y}) : ℝ≥0∞)
  have hw : (fun y ↦ (Nat.card ↥(S ∩ H ⁻¹' {y}) : ℝ≥0∞)) = B.indicator m := by
    funext y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy,heq y hy,← (hcount y hy).1]
    · rw [indicator_of_notMem hy,hem y hy]; simp
  have hzero : ((μHE[2] : Measure E).withDensity m) {q} = 0 := by
    apply withDensity_absolutelyContinuous
    have := Measure.nullSingletonClass_hausdorff E
      (show (0:ℝ) < ((2:ℕ) : ℝ) by norm_num)
    rw [Measure.euclideanHausdorffMeasure_def,smul_apply,measure_singleton,smul_zero]
  have hder : fderiv ℝ H = fderiv ℝ G := by
    funext z
    exact fderiv_add_const _
  have harea := counted_complex_conformal_area (G := H) hS
    ((hG.mono (hsub.trans sdiff_subset)).add contDiffOn_const)
    (by rw [hder]; exact fun z hz ↦ (hreg z (hsub hz)).2.1)
    (by rw [hder]; exact fun z hz ↦ (hreg z (hsub hz)).2.2.1)
    (by rw [hder]; exact fun z hz ↦ (hreg z (hsub hz)).2.2.2) hf
  rw [hw,withDensity_indicator hB,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← withDensity_apply _ hB,hder] at harea
  have hvol : (volume : Measure ℂ).restrict S = volume.restrict T := by
    ext A hA
    rw [Measure.restrict_apply hA,Measure.restrict_apply hA,show S = T \ {0} from rfl,
      ← inter_sdiff_assoc,measure_sdiff_null (measure_singleton _)]
  rw [hvol] at harea
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖fderiv ℝ G z‖^2) (volume.restrict T) :=
    (((hG.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.pow 2).mono
      (show T ⊆ ball (0:ℂ) R from fun _ hz ↦ hz.1)).aestronglyMeasurable hT.measurableSet
  rw [Measure.real,← measure_sdiff_null (s := ball q s) hzero,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hmeas]
  exact congrArg ENNReal.toReal harea

end LeanGeometry.Ilmanen1995
