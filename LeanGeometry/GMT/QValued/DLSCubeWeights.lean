module

public import LeanGeometry.GMT.QValued.DLSCubeFaces

/-!
# Dimension-independent face weights

Given face distances dᵢ and depth δ, raise a threshold t ∈ [δ,2δ]
until the positive parts of t−dᵢ have Euclidean norm δ. Their normalized
squares are the weights. Ordering the thresholds at two points allows
a one-sided comparison. Cauchy–Schwarz then controls total variation
without any dependence on the number of faces.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric

variable {m : ℕ} {a x y : Source m} {R : ℝ}
local notation "X" => Source m
local notation "I" => Fin m × Bool
local notation "C" => dlsClosedCube a R
local notation "F" => dlsCubeFace a R
local notation "δ" => dlsCubeDepth a R

private def part (a : X) (R : ℝ) (x : X) (t : ℝ) (i : I) :=
  max (t - dist (dlsCubeFace a R i x) x) 0

private def threshold (a : X) (R : ℝ) (x : X) : ℝ := by
  classical
  exact if h : ∃ t ∈ Icc (dlsCubeDepth a R x) (2 * dlsCubeDepth a R x),
      (∑ i, part a R x t i ^ 2) = dlsCubeDepth a R x ^ 2 then h.choose else 0

private def rootWeight (a : X) (R : ℝ) (x : X) (i : I) : ℝ :=
  part a R x (threshold a R x) i / dlsCubeDepth a R x

/-- Squared normalized truncated distances to the faces. -/
def dlsCubeWeight (a : X) (R : ℝ) (x : X) (i : I) : ℝ :=
  rootWeight a R x i ^ 2

local notation "w" => dlsCubeWeight a R
local notation "p" => rootWeight a R
local notation "τ" => threshold a R

theorem dlsCubeWeight_nonneg (a : X) (R : ℝ) (x : X) (i : I) :
    0 ≤ dlsCubeWeight a R x i := sq_nonneg _

private theorem rootWeight_nonneg (i : I) : 0 ≤ p x i :=
  div_nonneg (le_max_right _ _) (dlsCubeDepth_nonneg _ _ _)

variable [NeZero m]

private theorem threshold_spec (hR : 0 < R) (hx : x ∈ C) :
    τ x ∈ Icc (δ x) (2 * δ x) ∧ (∑ i, part a R x (τ x) i ^ 2) = δ x ^ 2 := by
  let S (t : ℝ) := ∑ i, part a R x t i ^ 2
  have hc : Continuous S := by unfold S part; fun_prop
  have hd := dlsCubeDepth_nonneg a R x
  have h₀ : S (δ x) ≤ δ x ^ 2 := by
    have hh (i : I) : part a R x (δ x) i = 0 :=
      max_eq_right (sub_nonpos.mpr (dlsCubeDepth_le_face hR hx i))
    simp only [S,hh,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      Finset.sum_const_zero,sq_nonneg]
  have h₁ : δ x ^ 2 ≤ S (2 * δ x) := by
    obtain ⟨i,hi⟩ := dlsCubeFace_nearest hR hx
    have hh : part a R x (2*δ x) i = δ x := by
      rw [part,hi,two_mul,add_sub_cancel_right,max_eq_left hd]
    exact (congrArg (fun u => u^2) hh.symm).trans_le
      (Finset.single_le_sum (f:=fun j => part a R x (2*δ x) j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have ht : ∃ t ∈ Icc (δ x) (2 * δ x), S t = δ x ^ 2 :=
    intermediate_value_Icc (by linarith) hc.continuousOn ⟨h₀,h₁⟩
  unfold threshold
  rw [dite_eq_left ht]
  exact ht.choose_spec

theorem dlsCubeWeight_sum (hR : 0 < R) (hx : x ∈ C) (hdx : 0 < δ x) :
    (∑ i, w x i) = 1 := by
  unfold dlsCubeWeight rootWeight
  simp_rw [div_pow,← Finset.sum_div,(threshold_spec hR hx).2,div_self (pow_ne_zero 2 hdx.ne')]

theorem dlsCubeWeight_support (hR : 0 < R) (hx : x ∈ C) {i : I} (hi : 0 < w x i) :
    dist (F i x) x < 2 * δ x := by
  apply lt_of_lt_of_le _ (threshold_spec hR hx).1.2
  by_contra! h
  have he : part a R x (τ x) i = 0 := max_eq_right (sub_nonpos.mpr h)
  simp [dlsCubeWeight,rootWeight,he] at hi


private theorem weighted_abs_le {u v A e D : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A)
    (he : 0 ≤ e) (hD : 0 ≤ D) (h : A * (u-v) ≤ e + D*u) :
    A * |u^2-v^2| ≤ 4 * (u*e) + 4 * D * u^2 + A * (v^2-u^2) := by
  rcases le_total (u^2) (v^2) with huv | huv
  · rw [abs_of_nonpos (sub_nonpos.mpr huv),neg_sub]
    exact le_add_of_nonneg_left (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr huv)]
  have hh : A * (u^2-v^2) ≤ 2*u * (e + D*u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*u))
    nlinarith only [mul_nonneg hA (sq_nonneg (u-v))]
  linarith only [hh]

private theorem variation_aux (hR : 0 < R) (hx : x ∈ C) (hy : y ∈ C)
    (hdx : 0 < δ x) (hdy : 0 < δ y) (ht : τ x ≤ τ y) :
    max (δ x) (δ y) * (∑ i, |w x i - w y i|) ≤ 12 * dist x y := by
  let e (i : I) := |dist (F i x) x - dist (F i y) y|
  let A := max (δ x) (δ y)
  have hA : 0 ≤ A := hdx.le.trans (le_max_left _ _)
  have hd : A ≤ δ x + dist x y := by
    refine max_le (le_add_of_nonneg_right dist_nonneg) ?_
    have h := (dlsCubeDepth_lipschitz a R).dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm y x] at h
    linarith [(le_abs_self _).trans h]
  have h₁ (i : I) : A * (p x i - p y i) ≤ e i + dist x y * p x i := by
    have h₂ : part a R x (τ x) i - part a R y (τ y) i ≤ e i := by
      refine (sub_le_sub_left (max_le_max (sub_le_sub ht (le_refl (dist (F i y) y))) (le_refl 0))
        (part a R x (τ x) i)).trans ?_
      refine (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
      simp only [sub_sub_sub_cancel_left,e,abs_sub_comm (dist (F i y) y),le_refl]
    have h₃ : δ x * p x i - δ y * p y i ≤ e i := by
      unfold rootWeight
      rw [mul_div_cancel₀ _ hdx.ne',mul_div_cancel₀ _ hdy.ne']
      exact h₂
    have h₄ := mul_le_mul_of_nonneg_right hd (rootWeight_nonneg (x:=x) (a:=a) (R:=R) i)
    have h₅ := mul_le_mul_of_nonneg_right (show δ y ≤ A from le_max_right _ _)
      (rootWeight_nonneg (x:=y) (a:=a) (R:=R) i)
    linarith only [h₃,h₄,h₅]
  have hsx : (∑ i, p x i ^ 2) = 1 := dlsCubeWeight_sum hR hx hdx
  have hsy : (∑ i, p y i ^ 2) = 1 := dlsCubeWeight_sum hR hy hdy
  have hd₂ : (∑ i, e i ^ 2) ≤ (2 * dist x y)^2 := by
    simp only [e,sq_abs]
    exact (dlsCubeFace_sum_sq a R x y).trans (by nlinarith [sq_nonneg (dist x y)])
  have hh : ∑ i, p x i * e i ≤ 2 * dist x y := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [hsx,Real.sqrt_one,one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,hd₂⟩
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    weighted_abs_le (rootWeight_nonneg i) hA (abs_nonneg _) dist_nonneg (h₁ i))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,Finset.sum_sub_distrib,hsx,hsy,sub_self,mul_zero]
  linarith only [hh]

/-- Dimension-independent variation, scaled by the distance to the boundary. -/
theorem dlsCubeWeight_variation (hR : 0 < R) (hx : x ∈ C) (hy : y ∈ C)
    (hdx : 0 < δ x) (hdy : 0 < δ y) :
    δ x * (∑ i, |w x i - w y i|) ≤ 12 * dist x y := by
  refine (mul_le_mul_of_nonneg_right (le_max_left _ (δ y))
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).trans ?_
  rcases le_total (τ x) (τ y) with h | h
  · exact variation_aux hR hx hy hdx hdy h
  simpa only [max_comm (δ y) (δ x),dist_comm y x,abs_sub_comm (w y _) (w x _)] using
    variation_aux hR hy hx hdy hdx h

end LeanGeometry.QValued
