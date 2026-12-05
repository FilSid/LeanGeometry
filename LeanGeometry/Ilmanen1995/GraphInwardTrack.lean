module

public import LeanGeometry.Ilmanen1995.LocalLipschitzInwardProduct
public import LeanGeometry.Ilmanen1995.VerticalGraphBandBox
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real

/-! # A line displacement of a locally Lipschitz graph -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped NNReal

/-- Move a point on the graph in a varying transverse direction. -/
@[expose] public def graphInwardTrack (φ a b : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + z.2 * a z.1, φ z.1 + z.2 * b z.1)

private theorem abs_snd_mul_sub_le {q p : ℝ × ℝ} {f : ℝ → ℝ} {L A e : ℝ≥0}
    (hLip : LipschitzWith L f) (hBound : |f p.1| ≤ (A : ℝ)) (hHeight : |q.2| ≤ (e : ℝ)) :
    |q.2 * f q.1 - p.2 * f p.1| ≤ ((e : ℝ) * L + A) * dist q p := by
  have hx : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hy : dist q.2 p.2 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hdf : |f q.1 - f p.1| ≤ (L : ℝ) * dist q p := by
    rw [← Real.dist_eq]
    exact (hLip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hx L.coe_nonneg)
  calc
    |q.2 * f q.1 - p.2 * f p.1|
      = |q.2 * (f q.1 - f p.1) + (q.2-p.2) * f p.1| := by ring_nf
    _ ≤ |q.2| * |f q.1-f p.1| + |q.2-p.2| * |f p.1| := by
      simpa only [abs_mul] using abs_add_le (q.2 * (f q.1-f p.1)) ((q.2-p.2) * f p.1)
    _ ≤ (e : ℝ) * ((L : ℝ) * dist q p) + dist q p * A := by
      rw [← Real.dist_eq q.2 p.2]
      exact add_le_add
        (mul_le_mul hHeight hdf (abs_nonneg _) e.coe_nonneg)
        (mul_le_mul hy hBound (abs_nonneg _) dist_nonneg)
    _ = ((e : ℝ) * L + A) * dist q p := by ring

/-- Quantitative local product for an actual additive displacement of a graph.
The hypotheses are independent coefficient bounds for the displacement field
and the graph, and apply on both sides of the graph before restriction. -/
public theorem isOpenEmbedding_graphInwardTrack_of_bounds
    {φ a b : ℝ → ℝ} {L La Lb A B e : ℝ≥0}
    (hφ : LipschitzWith L φ) (ha : LipschitzWith La a) (hb : LipschitzWith Lb b)
    (hA : ∀ x, |a x| ≤ (A : ℝ)) (hB : ∀ x, |b x - 1| ≤ (B : ℝ))
    (hSmallA : e * La + A < 1)
    (hSmallB : e * Lb + B + L * (2 + e * La + A) < 1) :
    IsOpenEmbedding (fun z : {q : ℝ × ℝ | |q.2| < (e : ℝ)} ↦
      graphInwardTrack φ a b z.val) := by
  let W : Set (ℝ × ℝ) := {q | |q.2| < (e : ℝ)}
  let u (z : ℝ × ℝ) := z.1 + z.2 * a z.1
  let δ (z : ℝ × ℝ) : ℝ × ℝ :=
    (z.2*a z.1, z.2*(b z.1-1) + (φ z.1-φ (u z)))
  let K₁ : ℝ≥0 := e * La + A
  let K₂ : ℝ≥0 := e * Lb + B + L * (2 + e * La + A)
  have hW : IsOpen W := isOpen_lt continuous_snd.abs continuous_const
  have hPerturb : LipschitzOnWith (max K₁ K₂) δ W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q hq p hp
    have hqa : |q.2| ≤ (e : ℝ) := le_of_lt hq
    have ha' := abs_snd_mul_sub_le (q := q) (p := p) ha (hA p.1) hqa
    have hb₀ : LipschitzWith Lb (fun x : ℝ ↦ b x-1) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (dist_sub_right (b x) (b y) 1).symm ▸ hb.dist_le_mul x y
    have hb' := abs_snd_mul_sub_le (q := q) (p := p) hb₀ (hB p.1) hqa
    have hx : |q.1-p.1| ≤ dist q p := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have hu : dist (u q) (u p) ≤ (1 + (e : ℝ)*La+A)*dist q p := by
      rw [Real.dist_eq]
      have hAdd : u q-u p = (q.1-p.1)+(q.2*a q.1-p.2*a p.1) := by dsimp [u]; ring
      rw [hAdd]
      refine (abs_add_le _ _).trans ?_
      linarith
    have hφx := hφ.dist_le_mul q.1 p.1
    have hφu := hφ.dist_le_mul (u q) (u p)
    rw [Real.dist_eq,Real.dist_eq] at hφx
    rw [Real.dist_eq] at hφu
    have hφu' := hφu.trans (mul_le_mul_of_nonneg_left hu L.coe_nonneg)
    have hφx' := hφx.trans (mul_le_mul_of_nonneg_left hx L.coe_nonneg)
    rw [Prod.dist_eq]
    apply max_le
    · rw [Real.dist_eq]
      exact ha'.trans (mul_le_mul_of_nonneg_right
        (by change (K₁ : ℝ) ≤ ((max K₁ K₂ : ℝ≥0) : ℝ); exact_mod_cast le_max_left K₁ K₂)
        dist_nonneg)
    · rw [Real.dist_eq]
      have hEq : (δ q).2-(δ p).2 =
          (q.2*(b q.1-1)-p.2*(b p.1-1)) + ((φ q.1-φ p.1)-(φ (u q)-φ (u p))) := by
        dsimp [δ]
        ring
      rw [hEq]
      apply (abs_add_le _ _).trans
      apply (add_le_add hb' (abs_sub _ _)).trans
      apply (add_le_add_right (add_le_add hφx' hφu') _).trans
      have hk : (K₂ : ℝ) ≤ ((max K₁ K₂ : ℝ≥0) : ℝ) := by
        exact_mod_cast le_max_right K₁ K₂
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hk dist_nonneg)
      norm_num [K₂]
      ring_nf
      exact le_rfl
  have hEmbedding := isOpenEmbedding_add_of_lipschitzOn_lt_one (E := ℝ × ℝ) hW (max_lt hSmallA hSmallB) hPerturb
  let flattenInv : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun w ↦ (w.1, w.2+φ w.1)
      invFun := fun w ↦ (w.1, w.2-φ w.1)
      left_inv := by intro w; simp
      right_inv := by intro w; simp
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.add (hφ.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.sub (hφ.continuous.comp continuous_fst)) }
  have hEq : (fun z : W ↦ graphInwardTrack φ a b z.val) =
      flattenInv ∘ (fun z : W ↦ z.val + δ z.val) := by
    funext z
    apply Prod.ext
    · rfl
    · change φ z.val.1 + z.val.2 * b z.val.1 =
        z.val.2 + (z.val.2*(b z.val.1-1) + (φ z.val.1-φ (u z.val))) + φ (u z.val)
      ring
  change IsOpenEmbedding (fun z : W ↦ graphInwardTrack φ a b z.val)
  rw [hEq]
  exact flattenInv.isOpenEmbedding.comp hEmbedding

/-- The same graph displacement sends zero, positive, and negative
parameters to the true graph, its epigraph interior side, and its
complement, respectively, under a strict transverse-slope condition. -/
public theorem graphInwardTrack_side
    {φ a b : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) (z : ℝ × ℝ)
    (hSlope : (L : ℝ) * |a z.1| < b z.1) :
    (graphInwardTrack φ a b z ∈ graphEpigraph φ ↔ 0 ≤ z.2) ∧
      (φ (graphInwardTrack φ a b z).1 < (graphInwardTrack φ a b z).2 ↔ 0 < z.2) := by
  let Δ := φ (z.1 + z.2*a z.1)-φ z.1
  have hΔ : |Δ| ≤ (L : ℝ) * (|z.2| * |a z.1|) := by
    have h := hφ.dist_le_mul (z.1+z.2*a z.1) z.1
    simpa [Δ, Real.dist_eq, abs_mul] using h
  have hLower := (abs_le.mp hΔ).1
  have hUpper := (abs_le.mp hΔ).2
  have hS (h : z.2 < 0) : z.2 * b z.1 < Δ := by
    rw [abs_of_neg h] at hLower
    have hh := mul_lt_mul_of_neg_left hSlope h
    linear_combination hh + hLower
  have hP (h : 0 < z.2) : Δ < z.2 * b z.1 := by
    rw [abs_of_pos h] at hUpper
    have hh := mul_lt_mul_of_pos_left hSlope h
    linear_combination hh + hUpper
  have hZ (h : z.2 = 0) : Δ = 0 := by simp [Δ,h]
  suffices (Δ ≤ z.2*b z.1 ↔ 0 ≤ z.2) ∧ (Δ < z.2*b z.1 ↔ 0 < z.2) by
    simpa only [Δ, sub_le_iff_le_add, sub_lt_iff_lt_add, add_comm, graphInwardTrack,
      graphEpigraph, mem_ofPred_eq] using this
  rcases lt_trichotomy z.2 0 with h | h | h
  · simp [not_le.mpr (hS h),not_le.mpr h,not_lt.mpr (hS h).le,not_lt.mpr h.le]
  · simp [h,hZ h]
  · simp [hP h,(hP h).le,h,h.le]

end LeanGeometry.Ilmanen1995
