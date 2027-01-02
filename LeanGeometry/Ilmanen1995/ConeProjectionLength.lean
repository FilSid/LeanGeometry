module

public import LeanGeometry.Ilmanen1995.ConeProjectionDerivative
public import LeanGeometry.Ilmanen1995.CyclicPiecewiseFenchel
import all LeanGeometry.Ilmanen1995.CyclicPiecewiseFenchel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Spherical length bounded by total curvature -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory NormedSpace Set Topology
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {x : E} {a b : ℝ}

/-- The projected curve has continuous speed on the entire closed arc. -/
public theorem continuousOn_curve_radial_speed
    (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 γ t) (hx : ∀ t ∈ Icc a b, γ t ≠ x) :
    ContinuousOn (fun t ↦ ‖deriv (fun u ↦ normalize (γ u - x)) t‖) (Icc a b) := by
  intro t ht
  have hc : ContDiffAt ℝ 2 (fun u ↦ γ u - x) t := (hγ t ht).sub contDiffAt_const
  have hn : ContDiffAt ℝ 2 (fun u ↦ normalize (γ u - x)) t :=
    ((hc.norm ℝ (sub_ne_zero.mpr (hx t ht))).inv
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx t ht)))).smul hc
  have hd : ContDiffAt ℝ 1 (deriv (fun u ↦ normalize (γ u - x))) t := hn.derivWithin (by decide)
  exact hd.continuousAt.norm.continuousWithinAt

/-- A single arc contributes a difference of endpoint angles. One-sided
FTC and the limit from k < 1 handle all radial tangencies on the arc. -/
public theorem angle_change_add_spherical_length_le_total_curvature
    (hab : a ≤ b) (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 γ t)
    (hv : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (hx : ∀ t ∈ Icc a b, γ t ≠ x) :
    Real.arccos ⟪normalize (γ b - x),normalize (deriv γ b)⟫_ℝ -
      Real.arccos ⟪normalize (γ a - x),normalize (deriv γ a)⟫_ℝ +
      (∫ t in a..b, ‖deriv (fun u ↦ normalize (γ u - x)) t‖) ≤
      ∫ t in a..b, ‖curveCurvatureVector γ t‖ * ‖deriv γ t‖ := by
  let T := fun z ↦ normalize (deriv γ z)
  let u := fun z ↦ normalize (γ z - x)
  let A := fun k z ↦ Real.arccos (k * ⟪u z,T z⟫_ℝ)
  let s := fun t ↦ ‖deriv γ t‖ / ‖γ t - x‖
  have hD (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 (deriv γ) t :=
    (hγ t ht).derivWithin (by decide)
  have hTC (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 T t :=
    (((hD t ht).norm ℝ (hv t ht)).inv (norm_ne_zero_iff.mpr (hv t ht))).smul (hD t ht)
  have hTC' : ContinuousOn T (Icc a b) := fun t ht ↦ (hTC t ht).continuousAt.continuousWithinAt
  have hU : ContinuousOn u (Icc a b) := by
    have htf : ContinuousOn (fun z ↦ γ z - x) (Icc a b) :=
      fun t ht ↦ ((hγ t ht).continuousAt.sub continuousAt_const).continuousWithinAt
    exact (htf.norm.inv₀ (fun t ht ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx t ht)))).smul htf
  have hs : ContinuousOn s (Icc a b) :=
    fun t ht ↦ (((hD t ht).continuousAt.norm).div ((hγ t ht).continuousAt.sub
      continuousAt_const).norm (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx t ht)))).continuousWithinAt
  have hC : ContinuousOn (fun t ↦ ‖deriv T t‖) (Icc a b) := by
    intro t ht
    have hc : ContDiffAt ℝ 0 (deriv T) t := (hTC t ht).derivWithin (by decide)
    exact hc.continuousAt.norm.continuousWithinAt
  have hV : ContinuousOn (fun t ↦ ‖deriv u t‖) (Icc a b) := continuousOn_curve_radial_speed hγ hx
  let L (k : ℝ) := A k b - A k a - Real.sqrt (1-k^2) * (∫ t in a..b, s t)
  have hL : Continuous L := by unfold L A; fun_prop
  have hl : Tendsto L (𝓝[<] 1) (𝓝 (L 1)) := hL.continuousAt.continuousWithinAt
  have hle : ∀ᶠ k in 𝓝[<] (1 : ℝ), L k ≤
      (∫ t in a..b, ‖deriv T t‖) - (∫ t in a..b, ‖deriv u t‖) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with k hk
    have hA : ContinuousOn (A k) (Icc a b) :=
      Real.continuous_arccos.comp_continuousOn (continuousOn_const.mul (hU.inner hTC'))
    have hA' (t) (ht : t ∈ Ioo a b) := deriv_angle_add_radial_speed_le
      (hγ t (Ioo_subset_Icc_self ht)) (hx t (Ioo_subset_Icc_self ht))
      (hv t (Ioo_subset_Icc_self ht)) hk
    have hS : ContinuousOn (fun t ↦ Real.sqrt (1-k^2) * s t) (Icc a b) :=
      continuousOn_const.mul hs
    have hi := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hA
      (fun t ht ↦ (hA' t ht).1.hasDerivAt.hasDerivWithinAt)
      (((hC.sub hV).add hS).integrableOn_compact (isCompact_Icc (a := a) (b := b)))
      (fun t ht ↦ (hA' t ht).2)
    simp only [Pi.add_apply] at hi
    rw [intervalIntegral.integral_add ((hC.sub hV).intervalIntegrable_of_Icc hab)
      (hS.intervalIntegrable_of_Icc hab)] at hi
    simp only [Pi.sub_apply] at hi
    rw [intervalIntegral.integral_sub
      (hC.intervalIntegrable_of_Icc hab) (hV.intervalIntegrable_of_Icc hab),
      intervalIntegral.integral_const_mul] at hi
    exact sub_le_iff_le_add.mpr hi
  have h := le_of_tendsto hl hle
  simp only [L,A,one_pow,one_mul,sub_self,Real.sqrt_zero,zero_mul,sub_zero] at h
  refine (le_sub_iff_add_le.mp h).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t ht
  exact (norm_curveCurvatureVector_mul_speed γ (hv t (uIcc_of_le hab ▸ ht))).symm

/-- The length of the spherical image of a closed regular curve never
exceeds its total curvature. -/
public theorem spherical_length_le_total_curvature
    (hab : a ≤ b) (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 γ t)
    (hv : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (hx : ∀ t ∈ Icc a b, γ t ≠ x)
    (hc : γ b = γ a) (hj : normalize (deriv γ b) = normalize (deriv γ a)) :
    (∫ t in a..b, ‖deriv (fun u ↦ normalize (γ u - x)) t‖) ≤
      ∫ t in a..b, ‖curveCurvatureVector γ t‖ * ‖deriv γ t‖ := by
  simpa only [hc,hj,sub_self,zero_add] using
    angle_change_add_spherical_length_le_total_curvature hab hγ hv hx

/-- The estimate for any finite cyclic list of regular pieces. Matching
oriented tangent directions suffice, even if endpoint speeds differ. -/
public theorem spherical_length_le_cyclic_piecewise_curvatureVector {n : ℕ}
    (Γ : Fin n → ℝ → E) (hΓ : ∀ i t, t ∈ Icc (0:ℝ) 1 → ContDiffAt ℝ 2 (Γ i) t)
    (hv : ∀ i t, t ∈ Icc (0:ℝ) 1 → deriv (Γ i) t ≠ 0)
    (hx : ∀ i t, t ∈ Icc (0:ℝ) 1 → Γ i t ≠ x)
    (hc : ∀ i j, finiteBoundaryAfter i j → Γ i 1 = Γ j 0)
    (hj : ∀ i j, finiteBoundaryAfter i j →
      normalize (deriv (Γ i) 1) = normalize (deriv (Γ j) 0)) :
    (∑ i, ∫ t in (0:ℝ)..1, ‖deriv (fun u ↦ normalize (Γ i u - x)) t‖) ≤
      ∑ i, ∫ t in (0:ℝ)..1, ‖curveCurvatureVector (Γ i) t‖ * ‖deriv (Γ i) t‖ := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    angle_change_add_spherical_length_le_total_curvature zero_le_one (hΓ i) (hv i) (hx i)
  simp_rw [hc _ _ (finiteBoundaryAfter_rotate _),hj _ _ (finiteBoundaryAfter_rotate _)] at h
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Equiv.sum_comp (finRotate n)
    (fun i ↦ Real.arccos ⟪normalize (Γ i 0 - x),normalize (deriv (Γ i) 0)⟫_ℝ),
    sub_self,zero_add] at h
  exact h

end LeanGeometry.Ilmanen1995
