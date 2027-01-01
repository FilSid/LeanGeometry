module

public import LeanGeometry.Ilmanen1995.CylinderArclength
import LeanGeometry.Ilmanen1995.C1TangentGraphMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A uniform area ratio for every positive radius cylinder -/

noncomputable section
namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff Topology ENNReal Real

local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {R r : ℝ}

private theorem arc_dist (R : ℝ) (x y : P) :
    dist (arc R x) (arc R y) ^ 2 =
      2 * R ^ 2 * (1 - Real.cos ((x.1 - y.1) / R)) + (x.2 - y.2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, sub_div, Real.cos_sub]
  simp [arc, Fin.sum_univ_succ, Real.norm_eq_abs]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq (x.1 / R) +
    R ^ 2 * Real.sin_sq_add_cos_sq (y.1 / R)

private theorem arc_lipschitz (hR : 0 < R) :
    LipschitzWith 1 (arc R ∘ Complex.measurableEquivRealProd) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg]
  change dist (arc R (x.re,x.im)) (arc R (y.re,y.im)) ^ 2 ≤ dist x y ^ 2
  rw [arc_dist, dist_eq_norm x y, Complex.sq_norm, Complex.normSq_apply]
  dsimp only [Complex.sub_re, Complex.sub_im]
  have hc := Real.one_sub_sq_div_two_le_cos (x := (x.re - y.re) / R)
  calc
    _ ≤ 2 * R^2 * (((x.re - y.re) / R)^2 / 2) + (x.im - y.im)^2 := by
      gcongr
      linarith only [hc]
    _ = _ := by field_simp

private theorem arc_angle_bound (hR : 0 < R) (x y : P)
    (ha : |x.1 - y.1| ≤ π * R) :
    |x.1 - y.1| ≤ π / 2 * dist (arc R x) (arc R y) := by
  have h : |(x.1 - y.1) / R| ≤ π := by
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    exact ha
  have hc := Real.cos_le_one_sub_mul_cos_sq h
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, arc_dist]
  calc
    _ = (π / 2) ^ 2 * (2 * R ^ 2 * (2 / π ^ 2 * ((x.1 - y.1) / R) ^ 2) + 0) := by
      field_simp; ring
    _ ≤ _ := by
      gcongr
      · linarith only [hc]
      · exact sq_nonneg _

private theorem arc_image_le (hR : 0 < R) (D : Set P) : μHE[2] (arc R '' D) ≤ volume D := by
  let e := Complex.measurableEquivRealProd
  have h := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
    ((arc_lipschitz hR).lipschitzOnWith (s := e ⁻¹' D)) 2
  rw [image_comp, image_preimage_eq D e.surjective, ENNReal.coe_one, one_pow, one_mul,
    show (μHE[2] : Measure ℂ) = volume by
      rw [← Complex.finrank_real_complex]; exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    ← e.measurableEmbedding.map_apply, Complex.volume_preserving_equiv_real_prod.map_eq] at h
  exact h

private theorem half_bound (hR : 0 < R) (z : E) (hr : 0 < r)
    (D : Set P) (hD : D ⊆ arc R ⁻¹' ball z r)
    (ha : ∀ x ∈ D, ∀ y ∈ D, |x.1 - y.1| ≤ π * R) :
    μHE[2] (arc R '' D) ≤ ENNReal.ofReal (4 * π * r^2) := by
  apply (arc_image_le hR D).trans
  rcases D.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [h]
  have hbox : D ⊆ Icc (y.1 - π*r) (y.1 + π*r) ×ˢ Icc (z 2 - r) (z 2 + r) := by
    intro x hx
    have hd : dist (arc R x) (arc R y) ≤ 2*r := by
      linarith only [mem_ball.mp (hD hx), mem_ball.mp (hD hy),
        dist_triangle (arc R x) z (arc R y), dist_comm z (arc R y)]
    have h1 := (arc_angle_bound hR x y (ha x hx y hy)).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
    have h2 : |x.2 - z 2| ≤ r := by
      have hk := PiLp.norm_apply_le (arc R x - z) (2 : Fin 3)
      rw [Real.norm_eq_abs, ← dist_eq_norm] at hk
      exact hk.trans (mem_ball.mp (hD hx)).le
    exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
      ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩⟩
  apply (measure_mono hbox).trans
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith [mul_pos Real.pi_pos hr] : 0 ≤ y.1 + π*r - (y.1 - π*r))]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private theorem arc_cover (hR : 0 < R) {y : E} (hy : y ∈ cylinder R) :
    ∃ x : P, |x.1| ≤ π * R ∧ arc R x = y := by
  let w : ℂ := ⟨y 0, y 1⟩
  have hn : ‖w‖ = R := by
    apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    exact hy
  refine ⟨(w.arg * R, y 2), ?_, ?_⟩
  · change |w.arg * R| ≤ _
    rw [abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi w) hR.le
  have hw : w ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hR)
  ext i
  fin_cases i
  · change R * Real.cos (w.arg * R / R) = w.re
    rw [mul_div_cancel_right₀ _ hR.ne', Complex.cos_arg hw, hn, mul_div_cancel₀ _ hR.ne']
  · change R * Real.sin (w.arg * R / R) = w.im
    rw [mul_div_cancel_right₀ _ hR.ne', Complex.sin_arg w, hn, mul_div_cancel₀ _ hR.ne']
  · rfl

public theorem area_bound (hR : 0 < R) (z : E) (r : ℝ) (hr : 0 < r) :
    μHE[2] (cylinder R ∩ ball z r) ≤ ENNReal.ofReal (8 * π * r^2) := by
  let D := arc R ⁻¹' ball z r
  let A := D ∩ Prod.fst ⁻¹' Icc (-(π*R)) 0
  let B := D ∩ Prod.fst ⁻¹' Icc 0 (π*R)
  have hsub : cylinder R ∩ ball z r ⊆ arc R '' A ∪ arc R '' B := by
    rintro y ⟨hy,hz⟩
    obtain ⟨x, hx, rfl⟩ := arc_cover hR hy
    rcases le_total x.1 0 with h | h
    · exact Or.inl ⟨x, ⟨hz, (abs_le.mp hx).1, h⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hz, h, (abs_le.mp hx).2⟩, rfl⟩
  have ha := half_bound hR z hr A inter_subset_left (by
    rintro x ⟨_, h1, h2⟩ y ⟨_, h3, h4⟩; rw [abs_le]; constructor <;> linarith)
  have hb := half_bound hR z hr B inter_subset_left (by
    rintro x ⟨_, h1, h2⟩ y ⟨_, h3, h4⟩; rw [abs_le]; constructor <;> linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add ha hb).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- In particular the initial surface satisfies (6) with D = 8. -/
public theorem initial_bound (hR : 0 < R) (z : E) (r : ℝ) (hr : 0 < r) :
    (∫⁻ w in ball z r, (Nat.card ↥(slice R ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
      ENNReal.ofReal (8 * π * r^2) := by
  have hc : (fun w : E ↦ (Nat.card ↥(slice R ⁻¹' {w}) : ℝ≥0∞)) =
      (cylinder R).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext w
    rw [← range_slice hR]
    by_cases hw : w ∈ range (slice R)
    · rw [indicator_of_mem hw]
      obtain ⟨x, rfl⟩ := hw
      have he : slice R ⁻¹' {slice R x} = {x} := Set.ext fun _ ↦ (injective hR).eq_iff
      simp [he]
    · rw [indicator_of_notMem hw, preimage_singleton_eq_empty.mpr hw]
      simp
  rw [hc, lintegral_indicator (closed_cylinder _).measurableSet, lintegral_const,
    Measure.restrict_apply_univ, one_mul, Measure.restrict_apply (closed_cylinder _).measurableSet]
  exact area_bound hR z r hr

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
