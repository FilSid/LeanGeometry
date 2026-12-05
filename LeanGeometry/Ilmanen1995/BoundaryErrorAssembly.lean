module

public import LeanGeometry.Ilmanen1995.Fenchel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The total-curvature estimate for the boundary terms of (9)

Fenchel absorbs the boundary-component term. The signed conormal integral
is controlled by Euclidean total curvature on each closed component.
-/

namespace LeanGeometry.Ilmanen1995

open Set MeasureTheory intervalIntegral
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The arclength curvature vector is continuous on any interval of
regularity of a twice continuously differentiable curve. -/
public theorem continuousOn_curveCurvatureVector_of_regular {γ : ℝ → E} {a b : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hReg : ∀ x ∈ Icc a b, deriv γ x ≠ 0) :
    ContinuousOn (curveCurvatureVector γ) (Icc a b) := by
  let U := {x | deriv γ x ≠ 0}
  let T : ℝ → E := fun x ↦ NormedSpace.normalize (deriv γ x)
  have hγ' : ContDiff ℝ 1 (deriv γ) := hγ.deriv'
  have hU : IsOpen U := isOpen_ne_fun hγ'.continuous continuous_const
  have hSpeed := hγ'.contDiffOn (s := U) |>.norm ℝ (fun _ hx ↦ hx)
  have hInv := hSpeed.inv (fun _ hx ↦ norm_ne_zero_iff.mpr hx)
  have hT : ContDiffOn ℝ 1 T U := hInv.smul hγ'.contDiffOn
  have hCT : ContinuousOn (deriv T) U :=
    (hT.deriv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  exact (hInv.continuousOn.smul hCT).mono hReg

/-- For the finite family of regular closed boundary components in (9),
the sum of `4πh` and twice the signed conormal curvature integral is at
most four times their Euclidean total curvature. -/
public theorem boundary_terms_le_four_total_curvature [CompleteSpace E] {ι : Type*}
    (s : Finset ι) (γ n : ι → ℝ → E) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, a i < b i) (hγ : ∀ i ∈ s, ContDiff ℝ 2 (γ i))
    (hReg : ∀ i ∈ s, ∀ x ∈ Icc (a i) (b i), deriv (γ i) x ≠ 0)
    (hClosed : ∀ i ∈ s, γ i (b i) = γ i (a i))
    (hTangent : ∀ i ∈ s,
      NormedSpace.normalize (deriv (γ i) (b i)) = NormedSpace.normalize (deriv (γ i) (a i)))
    (hn : ∀ i ∈ s, ContinuousOn (n i) (Icc (a i) (b i)))
    (hnUnit : ∀ i ∈ s, ∀ x ∈ Icc (a i) (b i), ‖n i x‖ = 1) :
    4 * Real.pi * (s.card : ℝ) +
      2 * (∑ i ∈ s, ∫ x in a i..b i,
        ⟪curveCurvatureVector (γ i) x, n i x⟫_ℝ * ‖deriv (γ i) x‖) ≤
      4 * (∑ i ∈ s, ∫ x in a i..b i,
        ‖curveCurvatureVector (γ i) x‖ * ‖deriv (γ i) x‖) := by
  have hFenchel := fenchel_sum_curvatureVector_integral s γ a b hab hγ hReg hClosed hTangent
  have hConormal :
      (∑ i ∈ s, ∫ x in a i..b i,
        ⟪curveCurvatureVector (γ i) x, n i x⟫_ℝ * ‖deriv (γ i) x‖) ≤
      ∑ i ∈ s, ∫ x in a i..b i, ‖curveCurvatureVector (γ i) x‖ * ‖deriv (γ i) x‖ := by
    apply Finset.sum_le_sum
    intro i hi
    have hκ := continuousOn_curveCurvatureVector_of_regular (hγ i hi) (hReg i hi)
    have hSpeed : ContinuousOn (fun x ↦ ‖deriv (γ i) x‖) (Icc (a i) (b i)) :=
      ((hγ i hi).deriv' : ContDiff ℝ 1 (deriv (γ i))).continuous.norm.continuousOn
    have h₁ := ((hκ.inner (𝕜 := ℝ) (hn i hi)).mul hSpeed).intervalIntegrable_of_Icc (μ := volume) (hab i hi).le
    have h₂ := (hκ.norm.mul hSpeed).intervalIntegrable_of_Icc (μ := volume) (hab i hi).le
    refine intervalIntegral.integral_mono_on (hab i hi).le h₁ h₂ fun x hx ↦ ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [hnUnit i hi x hx, mul_one] using real_inner_le_norm (curveCurvatureVector (γ i) x) (n i x)
  linarith only [hFenchel, hConormal]

end LeanGeometry.Ilmanen1995
