module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fenchel's inequality from the unit tangent curve -/

namespace LeanGeometry.Ilmanen1995

open Set Filter MeasureTheory InnerProductGeometry
open scoped Topology InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem inner_eq_zero_of_hasDerivAt_norm_one {T : ℝ → E} {x : ℝ} {v : E}
    (hT : HasDerivAt T v x) (hUnit : ∀ᶠ y in 𝓝 x, ‖T y‖ = 1) :
    ⟪T x, v⟫_ℝ = 0 := by
  have hEq : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 x] (fun y ↦ ‖T y‖ ^ 2) :=
    hUnit.mono fun y hy ↦ by simp [hy]
  have h := hT.norm_sq.unique ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hEq.symm)
  linarith

private theorem norm_deriv_arccos_inner_le {T : ℝ → E} {x : ℝ} {v p : E}
    (hT : HasDerivAt T v x) (hUnit : ∀ᶠ y in 𝓝 x, ‖T y‖ = 1) (hp : ‖p‖ < 1) :
    DifferentiableAt ℝ (fun y ↦ Real.arccos ⟪p, T y⟫_ℝ) x ∧
      ‖deriv (fun y ↦ Real.arccos ⟪p, T y⟫_ℝ) x‖ ≤ ‖v‖ := by
  have hx : ‖T x‖ = 1 := hUnit.self_of_nhds
  let u := ⟪p, T x⟫_ℝ
  have hu : |u| < 1 :=
    (abs_real_inner_le_norm p (T x)).trans_lt (by rw [hx, mul_one]; exact hp)
  have hu' := abs_lt.mp hu
  have hs : 0 < 1 - u ^ 2 := by nlinarith [mul_pos (show 0 < 1 + u by linarith) (show 0 < 1 - u by linarith)]
  have hRoot : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hs
  have hDu : HasDerivAt (fun y ↦ ⟪p, T y⟫_ℝ) ⟪p, v⟫_ℝ x := by
    simpa only [inner_zero_left, add_zero] using HasDerivAt.inner ℝ (hasDerivAt_const x p) hT
  have hArcComp := (Real.hasDerivAt_arccos (ne_of_gt hu'.1) (ne_of_lt hu'.2)).comp x hDu
  have hArc : HasDerivAt (fun y ↦ Real.arccos ⟪p, T y⟫_ℝ)
      (-(1 / Real.sqrt (1 - u ^ 2)) * ⟪p, v⟫_ℝ) x := by
    exact hArcComp
  refine ⟨hArc.differentiableAt, ?_⟩
  let w := p - u • T x
  have hw : ‖w‖ ^ 2 ≤ 1 - u ^ 2 := by
    dsimp only [w]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hx, mul_one, sq_abs]
    change ‖p‖ ^ 2 - 2 * (u * u) + u ^ 2 ≤ 1 - u ^ 2
    nlinarith [mul_pos (show 0 < 1 + ‖p‖ by positivity) (show 0 < 1 - ‖p‖ by linarith)]
  have hw' : ‖w‖ ≤ Real.sqrt (1 - u ^ 2) := by
    nlinarith [Real.sq_sqrt hs.le, norm_nonneg w]
  have hOrth := inner_eq_zero_of_hasDerivAt_norm_one hT hUnit
  have hInner : ⟪w, v⟫_ℝ = ⟪p, v⟫_ℝ := by
    simp [w, inner_sub_left, real_inner_smul_left, hOrth]
  have hAbs : |⟪p, v⟫_ℝ| ≤ Real.sqrt (1 - u ^ 2) * ‖v‖ :=
    (hInner ▸ abs_real_inner_le_norm w v).trans (mul_le_mul_of_nonneg_right hw' (norm_nonneg _))
  rw [hArc.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hRoot,
    one_div, inv_mul_eq_div]
  exact (div_le_iff₀ hRoot).2 (by simpa only [mul_comm] using hAbs)

/-- The unoriented angle between the endpoints of a differentiable unit
sphere path is bounded by the integral of its speed. -/
public theorem angle_le_integral_norm_deriv_of_norm_eq_one
    {T V : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hT : ContinuousOn T (Icc a b)) (hV : ∀ x ∈ Ioo a b, HasDerivAt T (V x) x)
    (hUnit : ∀ x ∈ Icc a b, ‖T x‖ = 1)
    (hInt : IntervalIntegrable (fun x ↦ ‖V x‖) volume a b) :
    angle (T a) (T b) ≤ ∫ x in a..b, ‖V x‖ := by
  have ha := hUnit a (left_mem_Icc.mpr hab)
  have hb := hUnit b (right_mem_Icc.mpr hab)
  let L : ℝ → ℝ := fun k ↦ Real.arccos (k * ⟪T a, T b⟫_ℝ) - Real.arccos k
  have hL : Continuous L :=
    (Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub Real.continuous_arccos
  have hlim : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 (L 1)) :=
    hL.continuousAt.continuousWithinAt
  have hEventually : ∀ᶠ k in 𝓝[<] (1 : ℝ), L k ≤ ∫ x in a..b, ‖V x‖ := by
    have hNear : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hNear] with k hk
    let p := k • T a
    let f : ℝ → ℝ := fun x ↦ Real.arccos ⟪p, T x⟫_ℝ
    have hp : ‖p‖ < 1 := by
      simpa [p, norm_smul, Real.norm_eq_abs, abs_of_pos hk.1, ha] using hk.2
    have hf : ContinuousOn f (Icc a b) :=
      Real.continuous_arccos.continuousOn.comp
        (continuousOn_const.inner hT) (Set.mapsTo_univ _ _)
    have hDer x (hx : x ∈ Ioo a b) :
        DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ ‖V x‖ := by
      apply norm_deriv_arccos_inner_le (hV x hx) _ hp
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hUnit y ⟨hy.1.le, hy.2.le⟩
    have h := norm_sub_le_integral_of_norm_deriv_le_of_le hab hf
      (fun x hx ↦ (hDer x hx).1.differentiableWithinAt)
      (ae_of_all _ (fun x hx ↦ (hDer x hx).2)) hInt
    have hEq : f b - f a = L k := by
      simp [f, L, p, real_inner_smul_left, ha]
    exact hEq ▸ (le_abs_self (f b - f a)).trans (by simpa only [Real.norm_eq_abs] using h)
  simpa [angle, ha, hb, L, Real.arccos_one] using le_of_tendsto hlim hEventually

private theorem inner_add_pos_of_angle_add_lt_pi {p q x : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1)
    (h : angle p x + angle q x < Real.pi) : 0 < ⟪p + q, x⟫_ℝ := by
  have hpx : angle p x ∈ Icc (0 : ℝ) Real.pi := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have hqx : Real.pi - angle q x ∈ Icc (0 : ℝ) Real.pi :=
    ⟨sub_nonneg.mpr (angle_le_pi _ _), sub_le_self _ (angle_nonneg _ _)⟩
  have hc := Real.strictAntiOn_cos hpx hqx (show angle p x < Real.pi - angle q x by linarith)
  rw [Real.cos_pi_sub, ← inner_eq_cos_angle_of_norm_eq_one hp hx,
    ← inner_eq_cos_angle_of_norm_eq_one hq hx] at hc
  rw [inner_add_left]
  linarith

/-- A closed unit sphere path with vanishing positive weighted mean has
length at least `2π`. For a regularly parametrized closed curve the weight
is its speed and the sphere path is its unit tangent. -/
public theorem two_pi_le_integral_norm_deriv_of_closed_unit_path [CompleteSpace E]
    {T V : ℝ → E} {speed : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hT : ContinuousOn T (Icc a b)) (hV : ∀ x ∈ Ioo a b, HasDerivAt T (V x) x)
    (hContV : ContinuousOn V (Icc a b)) (hUnit : ∀ x ∈ Icc a b, ‖T x‖ = 1)
    (hClosed : T b = T a)
    (hSpeed : ContinuousOn speed (Icc a b)) (hPos : ∀ x ∈ Icc a b, 0 < speed x)
    (hMean : (∫ x in a..b, speed x • T x) = 0) :
    2 * Real.pi ≤ ∫ x in a..b, ‖V x‖ := by
  by_contra! hLength
  let L : ℝ := ∫ x in a..b, ‖V x‖
  have hLen : L < 2 * Real.pi := hLength
  have hL₀ : 0 ≤ L := intervalIntegral.integral_nonneg_of_forall hab.le (fun _ ↦ norm_nonneg _)
  let C : ℝ → ℝ := fun x ↦ ∫ s in a..x, ‖V s‖
  have hInt {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      IntervalIntegrable (fun s ↦ ‖V s‖) volume x y :=
    (hContV.norm.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  have hC : ContinuousOn C (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' (hInt le_rfl hab.le le_rfl) left_mem_uIcc
  obtain ⟨m, hm, hHalf⟩ := intermediate_value_Icc hab.le hC
    (show L / 2 ∈ Icc (C a) (C b) from
      ⟨by dsimp [C]; rw [intervalIntegral.integral_same]; positivity,
        by change L / 2 ≤ L; linarith⟩)
  have hRest : (∫ x in m..b, ‖V x‖) = L / 2 := by
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hInt le_rfl hm.1 hm.2) (hInt hm.1 hm.2 le_rfl)
    change (∫ x in a..m, ‖V x‖) = L / 2 at hHalf
    change (∫ x in a..m, ‖V x‖) + (∫ x in m..b, ‖V x‖) = L at hAdd
    linarith
  have hAngle {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      angle (T x) (T y) ≤ ∫ u in x..y, ‖V u‖ :=
    angle_le_integral_norm_deriv_of_norm_eq_one hxy (hT.mono (Icc_subset_Icc hx hy))
      (fun u hu ↦ hV _ ⟨hx.trans_lt hu.1, hu.2.trans_le hy⟩)
      (fun u hu ↦ hUnit _ ⟨hx.trans hu.1, hu.2.trans hy⟩)
      (hInt hx hxy hy)
  have hAll x (hx : x ∈ Icc a b) : angle (T a) (T x) + angle (T m) (T x) < Real.pi := by
    by_cases hxm : x ≤ m
    · have h₁ := hAngle le_rfl hx.1 hx.2
      have h₂ := hAngle hx.1 hxm hm.2
      rw [angle_comm (T x) (T m)] at h₂
      have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (hInt le_rfl hx.1 hx.2) (hInt hx.1 hxm hm.2)
      change (∫ x in a..m, ‖V x‖) = L / 2 at hHalf
      linarith
    · have h₁ := hAngle hx.1 hx.2 le_rfl
      rw [angle_comm (T x) (T b), hClosed] at h₁
      have h₂ := hAngle hm.1 (le_of_not_ge hxm) hx.2
      have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (hInt hm.1 (le_of_not_ge hxm) hx.2) (hInt hx.1 hx.2 le_rfl)
      linarith
  let p := T a + T m
  have hDot x (hx : x ∈ Icc a b) : 0 < ⟪p, T x⟫_ℝ :=
    inner_add_pos_of_angle_add_lt_pi (hUnit _ (left_mem_Icc.mpr hab.le)) (hUnit _ hm)
      (hUnit x hx) (hAll x hx)
  let f : ℝ → ℝ := fun x ↦ speed x * ⟪p, T x⟫_ℝ
  have hf : ContinuousOn f (Icc a b) := hSpeed.mul (continuousOn_const.inner hT)
  have hPos' x (hx : x ∈ Icc a b) : 0 < f x := mul_pos (hPos x hx) (hDot x hx)
  have hPositive := intervalIntegral.integral_pos hab hf
    (fun x hx ↦ (hPos' x (Ioc_subset_Icc_self hx)).le)
    ⟨a, left_mem_Icc.mpr hab.le, hPos' a (left_mem_Icc.mpr hab.le)⟩
  have hW : IntervalIntegrable (fun x ↦ speed x • T x) volume a b :=
    (hSpeed.smul hT).intervalIntegrable_of_Icc hab.le
  have hIntZero : (∫ x in a..b, f x) = 0 := by
    calc
      (∫ x in a..b, f x) = ∫ x in a..b, (innerSL ℝ p) (speed x • T x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        simp [f]
      _ = (innerSL ℝ p) (∫ x in a..b, speed x • T x) :=
        (innerSL ℝ p).intervalIntegral_comp_comm hW
      _ = 0 := by rw [hMean, map_zero]
  exact (ne_of_gt hPositive) hIntZero

/-- Fenchel's total curvature bound for a regular C² parametrization of a
closed curve. Total curvature is the integral of the speed of the unit
tangent indicatrix, with no arclength parametrization required. -/
public theorem fenchel_total_curvature [CompleteSpace E] {γ : ℝ → E} {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 2 γ) (hReg : ∀ x ∈ Icc a b, deriv γ x ≠ 0)
    (hClosed : γ b = γ a)
    (hTangent : NormedSpace.normalize (deriv γ b) = NormedSpace.normalize (deriv γ a)) :
    2 * Real.pi ≤ ∫ x in a..b, ‖deriv (fun y ↦ NormedSpace.normalize (deriv γ y)) x‖ := by
  let U : Set ℝ := {x | deriv γ x ≠ 0}
  let T : ℝ → E := fun x ↦ NormedSpace.normalize (deriv γ x)
  have hγ' : ContDiff ℝ 1 (deriv γ) := hγ.deriv'
  have hU : IsOpen U := isOpen_ne_fun hγ'.continuous continuous_const
  have hI : Icc a b ⊆ U := hReg
  have hT : ContDiffOn ℝ 1 T U := by
    have hSpeed := hγ'.contDiffOn (s := U) |>.norm ℝ (fun _ hx ↦ hx)
    exact (hSpeed.inv (fun _ hx ↦ norm_ne_zero_iff.mpr hx)).smul hγ'.contDiffOn
  have hCT : ContinuousOn (deriv T) (Icc a b) :=
    (hT.deriv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.mono hI
  have hInt : (∫ x in a..b, ‖deriv γ x‖ • T x) = 0 := by
    have hFund := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      hγ.continuous.continuousOn
      (fun x _ ↦ (hγ.differentiable (by norm_num) x).hasDerivAt)
      (hγ'.continuous.intervalIntegrable a b)
    simpa only [T, NormedSpace.norm_smul_normalize, hClosed, sub_self] using hFund
  exact two_pi_le_integral_norm_deriv_of_closed_unit_path hab (hT.continuousOn.mono hI)
    (fun x hx ↦ ((hT.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hI (Ioo_subset_Icc_self hx)))).hasDerivAt)
    hCT (fun x hx ↦ NormedSpace.norm_normalize (hReg x hx)) hTangent
    hγ'.continuous.norm.continuousOn (fun x hx ↦ norm_pos_iff.mpr (hReg x hx)) hInt

/-- The ambient curvature vector of a regular parametrized curve is the
derivative of its unit tangent with respect to arclength. -/
@[expose] public noncomputable def curveCurvatureVector (γ : ℝ → E) (t : ℝ) : E :=
  ‖deriv γ t‖⁻¹ • deriv (fun u ↦ NormedSpace.normalize (deriv γ u)) t

/-- Multiplication by the arclength density cancels the inverse speed in
the curvature vector at any regular point. -/
public theorem norm_curveCurvatureVector_mul_speed (γ : ℝ → E) {t : ℝ} (h : deriv γ t ≠ 0) :
    ‖curveCurvatureVector γ t‖ * ‖deriv γ t‖ =
      ‖deriv (fun u ↦ NormedSpace.normalize (deriv γ u)) t‖ := by
  have hSpeed := norm_pos_iff.mpr h
  rw [curveCurvatureVector, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hSpeed),
    mul_right_comm, inv_mul_cancel₀ hSpeed.ne', one_mul]

/-- Fenchel's bound for the ambient curvature vector integrated against
arclength, the form used in Ilmanen's equation (12). -/
public theorem fenchel_curvatureVector_integral [CompleteSpace E] {γ : ℝ → E} {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 2 γ) (hReg : ∀ x ∈ Icc a b, deriv γ x ≠ 0)
    (hClosed : γ b = γ a)
    (hTangent : NormedSpace.normalize (deriv γ b) = NormedSpace.normalize (deriv γ a)) :
    2 * Real.pi ≤ ∫ x in a..b, ‖curveCurvatureVector γ x‖ * ‖deriv γ x‖ := by
  have hEq : (∫ x in a..b, ‖curveCurvatureVector γ x‖ * ‖deriv γ x‖) =
      ∫ x in a..b, ‖deriv (fun u ↦ NormedSpace.normalize (deriv γ u)) x‖ := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact norm_curveCurvatureVector_mul_speed γ (hReg x (uIcc_of_le hab.le ▸ hx))
  rw [hEq]
  exact fenchel_total_curvature hab hγ hReg hClosed hTangent

/-- Under an arclength parametrization, the curvature vector is the
acceleration. Local unit speed near the evaluation point suffices. -/
public theorem curveCurvatureVector_eq_deriv_deriv_of_unit_speed (γ : ℝ → E) {t : ℝ}
    (h : ∀ᶠ u in 𝓝 t, ‖deriv γ u‖ = 1) :
    curveCurvatureVector γ t = deriv (deriv γ) t := by
  have hEq : (fun u ↦ NormedSpace.normalize (deriv γ u)) =ᶠ[𝓝 t] deriv γ :=
    h.mono fun _ hu ↦ NormedSpace.normalize_eq_self_of_norm_eq_one hu
  rw [curveCurvatureVector, h.self_of_nhds, inv_one, one_smul, hEq.deriv_eq]

/-- The componentwise form of Fenchel's inequality used in Ilmanen's
equation (12). Every term is integrated against its own arclength
measure, and separate parametrizations are allowed. -/
public theorem fenchel_sum_curvatureVector_integral [CompleteSpace E] {ι : Type*}
    (s : Finset ι) (γ : ι → ℝ → E) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, a i < b i) (hγ : ∀ i ∈ s, ContDiff ℝ 2 (γ i))
    (hReg : ∀ i ∈ s, ∀ x ∈ Icc (a i) (b i), deriv (γ i) x ≠ 0)
    (hClosed : ∀ i ∈ s, γ i (b i) = γ i (a i))
    (hTangent : ∀ i ∈ s,
      NormedSpace.normalize (deriv (γ i) (b i)) = NormedSpace.normalize (deriv (γ i) (a i))) :
    2 * Real.pi * (s.card : ℝ) ≤
      ∑ i ∈ s, ∫ x in a i..b i, ‖curveCurvatureVector (γ i) x‖ * ‖deriv (γ i) x‖ := by
  calc
    _ = ∑ _i ∈ s, 2 * Real.pi := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i hi ↦
      fenchel_curvatureVector_integral (hab i hi) (hγ i hi) (hReg i hi)
        (hClosed i hi) (hTangent i hi)

end LeanGeometry.Ilmanen1995
