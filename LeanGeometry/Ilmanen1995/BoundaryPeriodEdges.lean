module

public import LeanGeometry.Ilmanen1995.TriangulatedBoundary
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Affine edge parameters and the subdivision of a boundary period -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual arclength density of signed geodesic curvature changes by the
positive speed of an affine parameter change. The conormal is pulled back
along the same parameter change. -/
public theorem signedGeodesicEdgeDensity_affine
    (γ n : ℝ → E) (a : ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    signedGeodesicEdgeDensity (fun u ↦ γ (a + c * u)) (fun u ↦ n (a + c * u)) t =
      c * signedGeodesicEdgeDensity γ n (a + c * t) := by
  have hDeriv (f : ℝ → E) (u : ℝ) :
      deriv (fun v ↦ f (a + c * v)) u = c • deriv f (a + c * u) := by
    exact (deriv_comp_mul_left c (fun v ↦ f (a + v)) u).trans
      (congrArg (c • ·) (deriv_comp_const_add f a (c * u)))
  let T (u : ℝ) := NormedSpace.normalize (deriv γ u)
  have hT : (fun u ↦ NormedSpace.normalize (deriv (fun v ↦ γ (a + c * v)) u)) =
      fun u ↦ T (a + c * u) := by
    funext u
    rw [hDeriv, NormedSpace.normalize_smul_of_pos hc]
  have hK : curveCurvatureVector (fun u ↦ γ (a + c * u)) t =
      curveCurvatureVector γ (a + c * t) := by
    rw [curveCurvatureVector, hT, hDeriv T, hDeriv γ, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    rfl
  unfold signedGeodesicEdgeDensity geodesicCurvature
  rw [hK, hDeriv γ, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  ring

/-- Geodesic curvature on an oriented subinterval equals the corresponding
unit-interval edge integral. -/
public theorem integral_signedGeodesicEdgeDensity_affine
    (γ n : ℝ → E) {a b : ℝ} (hab : a < b) :
    (∫ t in (0 : ℝ)..1,
      signedGeodesicEdgeDensity (fun u ↦ γ (a + (b - a) * u)) (fun u ↦ n (a + (b - a) * u)) t) =
    ∫ t in a..b, signedGeodesicEdgeDensity γ n t := by
  have hSub := sub_pos.mpr hab
  simp_rw [signedGeodesicEdgeDensity_affine γ n a hSub]
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one, add_sub_cancel] using
    (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (signedGeodesicEdgeDensity γ n) (b - a) a)

/-- A finite ordered subdivision of one period has the same total signed
geodesic curvature as the period integral. Each summand is the actual edge
density in its own positively oriented unit-interval parametrization. -/
public theorem sum_integral_signedGeodesicEdgeDensity_affine_eq_period
    (γ n : ℝ → E) {m : ℕ} (nodes : Fin (m + 1) → ℝ) (hNodes : StrictMono nodes)
    (hInt : IntervalIntegrable (signedGeodesicEdgeDensity γ n) volume (nodes 0) (nodes (Fin.last m))) :
    (∑ i : Fin m, ∫ t in (0 : ℝ)..1,
      signedGeodesicEdgeDensity
        (fun u ↦ γ (nodes i.castSucc + (nodes i.succ - nodes i.castSucc) * u))
        (fun u ↦ n (nodes i.castSucc + (nodes i.succ - nodes i.castSucc) * u)) t) =
      ∫ t in (nodes 0)..(nodes (Fin.last m)), signedGeodesicEdgeDensity γ n t := by
  let I (j : Fin (m + 1)) := ∫ t in (nodes 0)..(nodes j), signedGeodesicEdgeDensity γ n t
  have hBase (j : Fin (m + 1)) :
      IntervalIntegrable (signedGeodesicEdgeDensity γ n) volume (nodes 0) (nodes j) := by
    apply hInt.mono_set
    have h0 := hNodes.monotone (Fin.zero_le j)
    have hLast := hNodes.monotone (Fin.le_last j)
    rw [uIcc_of_le h0, uIcc_of_le (h0.trans hLast)]
    exact Icc_subset_Icc_right hLast
  have hSub (i : Fin m) :=
    intervalIntegral.integral_interval_sub_left (hBase i.succ) (hBase i.castSucc)
  simp_rw [integral_signedGeodesicEdgeDensity_affine γ n (hNodes Fin.castSucc_lt_succ), ← hSub]
  change (∑ i : Fin m, (I i.succ - I i.castSucc)) = I (Fin.last m)
  rw [Finset.sum_sub_distrib]
  have h₀ : I 0 = 0 := intervalIntegral.integral_same
  have h₁ := Fin.sum_univ_succ I
  have h₂ := Fin.sum_univ_castSucc I
  linarith only [h₀, h₁, h₂]

end LeanGeometry.Ilmanen1995
