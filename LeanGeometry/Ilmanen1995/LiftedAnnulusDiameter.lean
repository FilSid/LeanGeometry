module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Diameter of a lifted open annulus

Ilmanen (1995), §4, Theorem 1(iii), pp. 24–25. Connect two points of the
annulus by a circular arc and a radial segment, both strictly inside the
annulus. The estimate uses only the speed of the lift on these curves
and is uniform as the width of the annulus goes to zero.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set
open scoped ContDiff

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r R C : ℝ}

private theorem dist_le_of_complex_annulus_velocity (F : ℂ → E) (hr : 0 < r) (hC : 0 ≤ C)
    (hv : ∀ γ : ℝ → ℂ, ContDiff ℝ ∞ γ → ∀ t, ‖γ t‖ ∈ Ioo r R →
      DifferentiableAt ℝ (F ∘ γ) t ∧ ‖deriv (F ∘ γ) t‖ ≤ C * ‖deriv γ t‖)
    {z w : ℂ} (hz : ‖z‖ ∈ Ioo r R) (hw : ‖w‖ ∈ Ioo r R) :
    dist (F z) (F w) ≤ 10 * C * R := by
  have hR := (norm_nonneg z).trans hz.2.le
  let arc := circleMap 0 ‖z‖
  have ha (t : ℝ) : DifferentiableAt ℝ (F ∘ arc) t ∧
      ‖deriv (F ∘ arc) t‖ ≤ C * R := by
    obtain ⟨hd, hb⟩ := hv arc (contDiff_circleMap _ _) t
      (by simpa only [arc, norm_circleMap_zero, abs_norm] using hz)
    refine ⟨hd, hb.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    simpa only [arc, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
      norm_circleMap_zero, abs_norm] using hz.2.le
  have harc : dist (F z) (F (arc w.arg)) ≤ C * R * 8 := by
    have hb := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (ha t).1) (fun t _ ↦ (ha t).2) (mem_univ w.arg) (mem_univ z.arg)
    have ht : ‖z.arg - w.arg‖ ≤ 8 := by
      rw [Real.norm_eq_abs]
      linarith only [Complex.abs_arg_sub_arg_lt z w, Real.pi_lt_four]
    rw [dist_eq_norm]
    simpa only [comp_apply, arc, circleMap_zero_norm_arg] using
      hb.trans (mul_le_mul_of_nonneg_left ht (mul_nonneg hC hR))
  let ray := fun s : ℝ ↦ circleMap 0 s w.arg
  have hs : ContDiff ℝ ∞ ray := by
    simp only [ray, circleMap_zero]
    exact Complex.ofRealCLM.contDiff.mul contDiff_const
  have hd (s : ℝ) : ‖deriv ray s‖ = 1 := by
    have hray : HasDerivAt ray (Complex.exp (w.arg * Complex.I)) s := by
      simpa only [ray, circleMap_zero, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
        using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (Complex.exp (w.arg * Complex.I))
    rw [hray.deriv, Complex.norm_exp_ofReal_mul_I]
  have hb (s : ℝ) (h : s ∈ Ioo r R) : DifferentiableAt ℝ (F ∘ ray) s ∧
      ‖deriv (F ∘ ray) s‖ ≤ C := by
    obtain ⟨hdiff, hle⟩ := hv ray hs s
      (by simpa only [ray, norm_circleMap_zero, abs_of_pos (hr.trans h.1)] using h)
    exact ⟨hdiff, by simpa only [hd s, mul_one] using hle⟩
  have hray : dist (F (arc w.arg)) (F w) ≤ C * (2 * R) := by
    have h := (convex_Ioo r R).norm_image_sub_le_of_norm_deriv_le (fun s hs ↦ (hb s hs).1)
      (fun s hs ↦ (hb s hs).2) hw hz
    have hlen : ‖‖z‖ - ‖w‖‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans (by rw [norm_norm, norm_norm, two_mul]; exact add_le_add hz.2.le hw.2.le)
    rw [dist_eq_norm]
    simpa only [comp_apply, ray, arc, circleMap_zero_norm_arg] using
      h.trans (mul_le_mul_of_nonneg_left hlen hC)
  exact (dist_triangle _ (F (arc w.arg)) _).trans
    ((add_le_add harc hray).trans_eq (by ring))

/-- The lift need only be differentiable along smooth curves at times
when they meet the annulus. No bound is required inside its hole. -/
public theorem dist_le_of_annulus_velocity (F : E2 → E) {c : E2} (hr : 0 < r) (hC : 0 ≤ C)
    (hv : ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, dist (γ t) c ∈ Ioo r R →
      DifferentiableAt ℝ (F ∘ γ) t ∧ ‖deriv (F ∘ γ) t‖ ≤ C * ‖deriv γ t‖)
    {z w : E2} (hz : dist z c ∈ Ioo r R) (hw : dist w c ∈ Ioo r R) :
    dist (F z) (F w) ≤ 10 * C * R := by
  let L := Complex.orthonormalBasisOneI.repr
  let g : ℂ → E2 := fun u ↦ L u + c
  have hdist (u : ℂ) : dist (g u) c = ‖u‖ := by
    rw [dist_eq_norm, show g u = L u + c from rfl, add_sub_cancel_right, L.norm_map]
  have hg : ContDiff ℝ ∞ g := L.toContinuousLinearEquiv.contDiff.add contDiff_const
  have h (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t : ℝ) (ht : ‖γ t‖ ∈ Ioo r R) :
      DifferentiableAt ℝ ((F ∘ g) ∘ γ) t ∧ ‖deriv ((F ∘ g) ∘ γ) t‖ ≤ C * ‖deriv γ t‖ := by
    have hder : HasDerivAt (g ∘ γ) (L (deriv γ t)) t :=
      (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((hγ.differentiable (by simp)) t).hasDerivAt).add_const c
    have hd := hv (g ∘ γ) (hg.comp hγ) t (by rwa [comp_apply, hdist])
    rw [hder.deriv, L.norm_map] at hd
    exact hd
  have hmem {x : E2} (hx : dist x c ∈ Ioo r R) : ‖L.symm (x - c)‖ ∈ Ioo r R := by
    rwa [L.symm.norm_map, ← dist_eq_norm]
  simpa only [comp_apply, g, L.apply_symm_apply, sub_add_cancel] using
    dist_le_of_complex_annulus_velocity (F ∘ g) hr hC h (hmem hz) (hmem hw)

/-- Use the estimate on an entire collar in the image of a coordinate
annulus. In applications `f` is the inverse of a disk chart and `G` is
the ambient position after lifting. Exclusion of the inner image suffices
to guarantee that both chosen preimages are outside the closed hole. -/
public theorem dist_le_of_annulus_velocity_image {N : Type*} (G : N → E) (f : E2 → N)
    {c : E2} (hr : 0 < r) (hC : 0 ≤ C)
    (hv : ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, dist (γ t) c ∈ Ioo r R →
      DifferentiableAt ℝ ((G ∘ f) ∘ γ) t ∧ ‖deriv ((G ∘ f) ∘ γ) t‖ ≤ C * ‖deriv γ t‖)
    {z w : N} (hz : z ∈ f '' ball c R \ f '' closedBall c r)
    (hw : w ∈ f '' ball c R \ f '' closedBall c r) :
    dist (G z) (G w) ≤ 10 * C * R := by
  obtain ⟨⟨u, hu, rfl⟩, hu'⟩ := hz
  obtain ⟨⟨v, hvc, rfl⟩, hv'⟩ := hw
  exact dist_le_of_annulus_velocity (G ∘ f) hr hC hv (z := u) (w := v)
    ⟨lt_of_not_ge fun h ↦ hu' (mem_image_of_mem f (mem_closedBall.mpr h)), hu⟩
    ⟨lt_of_not_ge fun h ↦ hv' (mem_image_of_mem f (mem_closedBall.mpr h)), hvc⟩

end LeanGeometry.Ilmanen1995
