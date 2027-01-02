module

public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
public import LeanGeometry.Ilmanen1995.UniformCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Density-controlled area of arbitrary closed balls on the limit slice -/

namespace LeanGeometry.Ilmanen1995
open Filter MeasureTheory Metric Huisken1990

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : ℝ → Measure E} {y : E} {T d : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E}

/-- The translated Gaussian bound at pole time one squared radius ahead
controls the entire closed ball, even when its sphere carries mass. -/
public theorem HasIntegralGaussianBlowup.closedBall_mass_le
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d) (p : E) {t : ℝ} (ht : 0 < t) :
    (ν (-1)).real (closedBall p t) ≤ gaussianBallGrowthConstant * d * t ^ 2 := by
  obtain ⟨hw, _, _, _, _, _, _, _, _, hd, _⟩ := h
  obtain ⟨_, _, _, hl⟩ := hw
  have : IsFiniteMeasureOnCompacts (ν (-1)) := (hl (-1) (by simp)).2.1
  have hs : (-1 : ℝ) < -1 + t ^ 2 := lt_add_of_pos_right _ (sq_pos_of_pos ht)
  obtain ⟨hi, hb⟩ := (hd.2 (-1) (by norm_num)).2 p _ hs
  let c := gaussianBallGrowthConstant * t ^ 2
  have hc : 0 < c := by unfold c gaussianBallGrowthConstant; positivity
  have he : (ν (-1)).real (closedBall p t) * c⁻¹ ≤ d := by
    calc
      _ = ∫ _ in closedBall p t, c⁻¹ ∂(ν (-1)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in closedBall p t, backwardGaussian 2 (-1 + t ^ 2) (x - p) (-1) ∂(ν (-1)) := by
        refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
          hi.integrableOn measurableSet_closedBall ?_
        intro x hx
        exact backwardGaussian_two_lower_on_ball ht (by simpa [dist_eq_norm] using mem_closedBall.mp hx)
      _ ≤ surfaceGaussianMass (ν (-1)) p (-1 + t ^ 2) (-1) :=
        setIntegral_le_integral hi (.of_forall fun _ ↦ (backwardGaussian_pos 2 hs _).le)
      _ ≤ _ := hb
  rw [← div_eq_mul_inv, div_le_iff₀ hc] at he
  unfold c at he
  linarith only [he]

end LeanGeometry.Ilmanen1995
