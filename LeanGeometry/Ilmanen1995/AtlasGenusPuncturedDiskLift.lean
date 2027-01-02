module

public import LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
public import LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionInverse
public import LeanGeometry.Ilmanen1995.AtlasGenusSingleIndexTransfer
public import LeanGeometry.Ilmanen1995.EmbeddedEndNormalBalance
public import LeanGeometry.Ilmanen1995.MaterialProjectionCounting
public import LeanGeometry.Ilmanen1995.OpenPatchProjectionCover
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionInverse
import all LeanGeometry.Ilmanen1995.AtlasGenusSingleIndexTransfer
import all LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Punctured-Disk Path-Detour Lipschitz Bound and Degree-1 Smooth Normal Lift

This module proves:
1. `norm_sub_le_two_mul_of_punctured_ball`: for any `C¹` map `Ψ : P → E` on a 2D open ball
   minus finitely many pairwise-disjoint interior closed balls (possibly degenerate points of
   radius `0`), an operator-norm derivative bound `‖fderiv ℝ Ψ u‖ ≤ M_lip` yields the global
   Lipschitz bound `‖Ψ u₁ - Ψ u₂‖ ≤ 2 * M_lip * ‖u₁ - u₂‖`, proved by detouring around each
   intersected enlarged closed disk along its shorter circular arc (length ratio `≤ π / 2 ≤ 2`).
2. `exists_smooth_normal_lift_on_punctured_ball`: upgrades a degree-1 orthogonal-projection
   covering over a punctured 2D disk `B_both` to a smooth injective local-diffeomorphism lift
   `Φ_α` inverting `r_ret ∘ (S (D.diag k)).position` on `W_α \ B_set_α`, using the path-detour
   Lipschitz bound and normal-fiber tilt for injectivity, Jacobian area comparison for
   nonemptiness, proper covering theory over `closure U_low`, and chartwise Jacobian upper
   bounds against the embedded area bound for fiber cardinality `1`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

/-! ## Section 1: 2D Punctured-Disk Path-Detour Lipschitz Bound -/

section PuncturedDiskLipschitz

/-- Given a finite family of pairwise-disjoint closed balls inside `Metric.ball c₀ R'`
that all avoid `0` and `(L : ℂ)`, there exists a uniform positive inflation `ε > 0` such that
the inflated closed balls remain inside `Metric.ball c₀ R'`, remain pairwise disjoint, and
still avoid `0` and `(L : ℂ)`. -/
private theorem exists_inflated_disjoint_closedBalls
    {ι : Type*} {c₀ : ℂ} {R' L : ℝ}
    (t : Finset ι) (p : ι → ℂ) (d : ι → ℝ)
    (hd : ∀ v ∈ t, 0 ≤ d v)
    (hpw : ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
      Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w)))
    (hball_in : ∀ v ∈ t, Metric.closedBall (p v) (d v) ⊆ Metric.ball c₀ R')
    (h0_not : ∀ v ∈ t, (0 : ℂ) ∉ Metric.closedBall (p v) (d v))
    (hL_not : ∀ v ∈ t, (L : ℂ) ∉ Metric.closedBall (p v) (d v)) :
    ∃ ε > 0,
      (∀ v ∈ t, Metric.closedBall (p v) (d v + ε) ⊆ Metric.ball c₀ R') ∧
      (∀ v ∈ t, ∀ w ∈ t, v ≠ w →
        Disjoint (Metric.closedBall (p v) (d v + ε)) (Metric.closedBall (p w) (d w + ε))) ∧
      (∀ v ∈ t, (0 : ℂ) ∉ Metric.closedBall (p v) (d v + ε)) ∧
      (∀ v ∈ t, (L : ℂ) ∉ Metric.closedBall (p v) (d v + ε)) := by
  classical
  have hsingle : ∀ v ∈ t, ∃ δ > 0,
      Metric.closedBall (p v) (d v + δ) ⊆ Metric.ball c₀ R' ∧
      (0 : ℂ) ∉ Metric.closedBall (p v) (d v + δ) ∧
      (L : ℂ) ∉ Metric.closedBall (p v) (d v + δ) ∧
      ∀ w ∈ t, w ≠ v →
        Disjoint (Metric.closedBall (p v) (d v + δ)) (Metric.closedBall (p w) (d w)) := by
    intro v hv
    let O_out : Set ℂ := Metric.ball c₀ R' ∩ ({(0 : ℂ)}ᶜ ∩ {(L : ℂ)}ᶜ) ∩
      ⋂ w ∈ t.erase v, (Metric.closedBall (p w) (d w))ᶜ
    have hO_open : IsOpen O_out :=
      (Metric.isOpen_ball.inter (isClosed_singleton.isOpen_compl.inter
        isClosed_singleton.isOpen_compl)).inter
        (isOpen_biInter_finset fun _ _ ↦ Metric.isClosed_closedBall.isOpen_compl)
    have hsub_O : Metric.closedBall (p v) (d v) ⊆ O_out := by
      refine subset_inter (subset_inter (hball_in v hv) (subset_inter ?_ ?_))
        (subset_iInter₂ fun w hw ↦ ?_)
      · intro z hz h0; exact h0_not v hv (by rwa [show (0 : ℂ) = z from h0.symm])
      · intro z hz hL; exact hL_not v hv (by rwa [show (L : ℂ) = z from hL.symm])
      · have ⟨hne, hwt⟩ := Finset.mem_erase.mp hw
        exact Set.disjoint_left.mp (hpw v hv w hwt hne.symm)
    obtain ⟨r, hr, hrsub⟩ :=
      (ProperSpace.isCompact_closedBall (p v) (d v)).exists_thickening_subset_open hO_open hsub_O
    refine ⟨r / 2, half_pos hr, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hxb : x ∈ Metric.ball (p v) (d v + r) :=
        Metric.closedBall_subset_ball (by linarith) hx
      have hth : x ∈ Metric.thickening r (Metric.closedBall (p v) (d v)) := by
        rw [Metric.mem_thickening_iff]
        by_cases hxB : x ∈ Metric.closedBall (p v) (d v)
        · exact ⟨x, hxB, by simpa using hr⟩
        · have hgt : d v < dist x (p v) := by simpa [Metric.mem_closedBall, not_le] using hxB
          have hpos : 0 < dist x (p v) := lt_of_le_of_lt (hd v hv) hgt
          let q : ℂ := p v + ((d v / dist x (p v)) : ℝ) • (x - p v)
          have hqB : q ∈ Metric.closedBall (p v) (d v) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (hd v hv) hpos.le), ← dist_eq_norm,
              div_mul_cancel₀ _ hpos.ne', le_refl]
          have hxq : dist x q < r := by
            rw [dist_eq_norm]
            have heq : x - q = ((1 - d v / dist x (p v)) : ℝ) • (x - p v) := by
              simp only [q, Complex.real_smul]; push_cast; ring
            rw [heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
            have h1nn : 0 ≤ 1 - d v / dist x (p v) := by
              rw [sub_nonneg, div_le_one hpos]; exact hgt.le
            rw [abs_of_nonneg h1nn, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
            linarith [Metric.mem_ball.mp hxb]
          exact ⟨q, hqB, hxq⟩
      exact (hrsub hth).1.1
    · intro h0
      have hth : (0 : ℂ) ∈ Metric.thickening r (Metric.closedBall (p v) (d v)) := by
        rw [Metric.mem_thickening_iff]
        have hgt : d v < dist (0 : ℂ) (p v) := by
          simpa [Metric.mem_closedBall, not_le] using h0_not v hv
        have hpos : 0 < dist (0 : ℂ) (p v) := lt_of_le_of_lt (hd v hv) hgt
        let q : ℂ := p v + ((d v / dist (0 : ℂ) (p v)) : ℝ) • ((0 : ℂ) - p v)
        have hqB : q ∈ Metric.closedBall (p v) (d v) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (hd v hv) hpos.le), ← dist_eq_norm,
            div_mul_cancel₀ _ hpos.ne', le_refl]
        have hxq : dist (0 : ℂ) q < r := by
          rw [dist_eq_norm]
          have heq : (0 : ℂ) - q = ((1 - d v / dist (0 : ℂ) (p v)) : ℝ) • ((0 : ℂ) - p v) := by
            simp only [q, Complex.real_smul]; push_cast; ring
          rw [heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
          have h1nn : 0 ≤ 1 - d v / dist (0 : ℂ) (p v) := by
            rw [sub_nonneg, div_le_one hpos]; exact hgt.le
          rw [abs_of_nonneg h1nn, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
          linarith [Metric.mem_closedBall.mp h0]
        exact ⟨q, hqB, hxq⟩
      exact (hrsub hth).1.2.1 rfl
    · intro hL
      have hth : (L : ℂ) ∈ Metric.thickening r (Metric.closedBall (p v) (d v)) := by
        rw [Metric.mem_thickening_iff]
        have hgt : d v < dist (L : ℂ) (p v) := by
          simpa [Metric.mem_closedBall, not_le] using hL_not v hv
        have hpos : 0 < dist (L : ℂ) (p v) := lt_of_le_of_lt (hd v hv) hgt
        let q : ℂ := p v + ((d v / dist (L : ℂ) (p v)) : ℝ) • ((L : ℂ) - p v)
        have hqB : q ∈ Metric.closedBall (p v) (d v) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (hd v hv) hpos.le), ← dist_eq_norm,
            div_mul_cancel₀ _ hpos.ne', le_refl]
        have hxq : dist (L : ℂ) q < r := by
          rw [dist_eq_norm]
          have heq : (L : ℂ) - q = ((1 - d v / dist (L : ℂ) (p v)) : ℝ) • ((L : ℂ) - p v) := by
            simp only [q, Complex.real_smul]; push_cast; ring
          rw [heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
          have h1nn : 0 ≤ 1 - d v / dist (L : ℂ) (p v) := by
            rw [sub_nonneg, div_le_one hpos]; exact hgt.le
          rw [abs_of_nonneg h1nn, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
          linarith [Metric.mem_closedBall.mp hL]
        exact ⟨q, hqB, hxq⟩
      exact (hrsub hth).1.2.2 rfl
    · intro w hw hne
      refine Set.disjoint_left.mpr fun x hxv hxw ↦ ?_
      have hth : x ∈ Metric.thickening r (Metric.closedBall (p v) (d v)) := by
        rw [Metric.mem_thickening_iff]
        by_cases hxB : x ∈ Metric.closedBall (p v) (d v)
        · exact ⟨x, hxB, by simpa using hr⟩
        · have hgt : d v < dist x (p v) := by simpa [Metric.mem_closedBall, not_le] using hxB
          have hpos : 0 < dist x (p v) := lt_of_le_of_lt (hd v hv) hgt
          let q : ℂ := p v + ((d v / dist x (p v)) : ℝ) • (x - p v)
          have hqB : q ∈ Metric.closedBall (p v) (d v) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (hd v hv) hpos.le), ← dist_eq_norm,
              div_mul_cancel₀ _ hpos.ne', le_refl]
          have hxq : dist x q < r := by
            rw [dist_eq_norm]
            have heq : x - q = ((1 - d v / dist x (p v)) : ℝ) • (x - p v) := by
              simp only [q, Complex.real_smul]; push_cast; ring
            rw [heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
            have h1nn : 0 ≤ 1 - d v / dist x (p v) := by
              rw [sub_nonneg, div_le_one hpos]; exact hgt.le
            rw [abs_of_nonneg h1nn, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
            linarith [Metric.mem_closedBall.mp hxv]
          exact ⟨q, hqB, hxq⟩
      exact (mem_iInter₂.mp (hrsub hth).2 w (Finset.mem_erase.mpr ⟨hne, hw⟩)) hxw
  choose δ hδ_pos hδ_in hδ_0 hδ_L hδ_disj using fun v : t ↦ hsingle v.1 v.2
  let ε : ℝ := if hne : t.Nonempty then
    (t.attach.image (fun v ↦ δ v)).min' (by simpa using hne) / 3 else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with hne
    · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp
        (Finset.min'_mem (t.attach.image (fun v ↦ δ v)) (by simpa using hne))
      linarith [hδ_pos v]
    · norm_num
  have hε_le : ∀ v : t, 3 * ε ≤ δ v := by
    intro v
    dsimp [ε]
    rw [dite_eq_left ⟨v.1, v.2⟩]
    have hle := Finset.min'_le (t.attach.image (fun u ↦ δ u)) (δ v)
      (Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩)
    linarith
  refine ⟨ε, hε_pos, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (Metric.closedBall_subset_closedBall (by linarith [hε_le ⟨v, hv⟩])).trans (hδ_in ⟨v, hv⟩)
  · intro v hv w hw hne
    refine Set.disjoint_left.mpr fun x hxv hxw ↦ ?_
    have hdv := Metric.mem_closedBall.mp hxv
    have hdw := Metric.mem_closedBall.mp hxw
    have htri : dist (p v) (p w) ≤ d v + d w + 2 * ε := by
      have := dist_triangle (p v) x (p w)
      rw [dist_comm (p v) x] at this
      linarith
    have hne_pw : p v ≠ p w := fun heq ↦
      Set.disjoint_left.mp (hpw v hv w hw hne)
        (Metric.mem_closedBall_self (hd v hv)) (heq ▸ Metric.mem_closedBall_self (hd w hw))
    have hpos : 0 < dist (p v) (p w) := dist_pos.mpr hne_pw
    let q : ℂ := p w + (min (d w / dist (p v) (p w)) 1 : ℝ) • (p v - p w)
    have hq_w : q ∈ Metric.closedBall (p w) (d w) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
      have hnn : 0 ≤ min (d w / dist (p v) (p w)) 1 :=
        le_min (div_nonneg (hd w hw) hpos.le) zero_le_one
      rw [abs_of_nonneg hnn]
      calc min (d w / dist (p v) (p w)) 1 * dist (p v) (p w)
          ≤ (d w / dist (p v) (p w)) * dist (p v) (p w) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le
        _ = d w := div_mul_cancel₀ _ hpos.ne'
    have hq_v : q ∈ Metric.closedBall (p v) (d v + δ ⟨v, hv⟩) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have heq : q - p v = ((min (d w / dist (p v) (p w)) 1 - 1) : ℝ) • (p v - p w) := by
        simp only [q, Complex.real_smul]; push_cast; ring
      rw [heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
      have hle1 : min (d w / dist (p v) (p w)) 1 - 1 ≤ 0 := by
        linarith [min_le_right (d w / dist (p v) (p w)) 1]
      rw [abs_of_nonpos hle1]
      by_cases hdw_le : d w ≤ dist (p v) (p w)
      · rw [min_eq_left ((div_le_one hpos).mpr hdw_le), neg_sub, sub_mul, one_mul,
          div_mul_cancel₀ _ hpos.ne']
        linarith [hε_le ⟨v, hv⟩]
      · push Not at hdw_le
        rw [min_eq_right ((one_le_div hpos).mpr hdw_le.le)]
        simp; linarith [hd v hv, hδ_pos ⟨v, hv⟩]
    exact Set.disjoint_left.mp (hδ_disj ⟨v, hv⟩ w hw hne.symm) hq_v hq_w
  · intro v hv h0
    exact hδ_0 ⟨v, hv⟩ (Metric.closedBall_subset_closedBall (by linarith [hε_le ⟨v, hv⟩]) h0)
  · intro v hv hL
    exact hδ_L ⟨v, hv⟩ (Metric.closedBall_subset_closedBall (by linarith [hε_le ⟨v, hv⟩]) hL)

/-- Along the shorter circular arc of `Metric.sphere p r` joining the two real-axis
intersection points `a = p.re - √(r² - p.im²)` and `b = p.re + √(r² - p.im²)`, a `C¹` map
with derivative norm `≤ M_lip` changes by at most `2 * M_lip * (b - a)` (since the arc-to-chord
ratio is `≤ π / 2 < 2`). -/
private theorem norm_sub_le_two_mul_chord_on_circle_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set ℂ} (hB_open : IsOpen B) {φ : ℂ → E} {M_lip : ℝ} (hM : 0 ≤ M_lip)
    (hφ_c1 : ContDiffOn ℝ 1 φ B)
    (hφ_deriv : ∀ z ∈ B, ‖fderiv ℝ φ z‖ ≤ M_lip)
    {p : ℂ} {r : ℝ} (hr : 0 < r) (him : |p.im| < r)
    (hsph : Metric.sphere p r ⊆ B) :
    let h := Real.sqrt (r ^ 2 - p.im ^ 2)
    ‖φ ((p.re + h : ℝ) : ℂ) - φ ((p.re - h : ℝ) : ℂ)‖ ≤ 2 * M_lip * (2 * h) := by
  intro h
  have hdiff_pos : 0 < r ^ 2 - p.im ^ 2 := by
    have : p.im ^ 2 < r ^ 2 := by nlinarith [abs_nonneg p.im, sq_abs p.im]
    linarith
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hdiff_pos
  let α : ℝ := Real.arcsin (|p.im| / r)
  have hrat_nn : 0 ≤ |p.im| / r := div_nonneg (abs_nonneg _) hr.le
  have hrat_lt : |p.im| / r < 1 := (div_lt_one hr).mpr him
  have hα_nn : 0 ≤ α := Real.arcsin_nonneg.mpr hrat_nn
  have hα_lt : α < Real.pi / 2 := by
    have := Real.arcsin_lt_pi_div_two.mpr hrat_lt
    exact this
  have hsin_α : Real.sin α = |p.im| / r := Real.sin_arcsin (by linarith) hrat_lt.le
  have hcos_α : Real.cos α = h / r := by
    rw [Real.cos_arcsin]
    have heq : 1 - (|p.im| / r) ^ 2 = (r ^ 2 - p.im ^ 2) / r ^ 2 := by
      rw [div_pow, sq_abs]; field_simp [hr.ne']
    rw [heq, Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hr.le]
  let γ : ℝ → ℂ := fun θ ↦
    ((p.re + r * Real.cos θ : ℝ) : ℂ) + ((p.im + r * Real.sin θ : ℝ) : ℂ) * Complex.I
  let γ' : ℝ → ℂ := fun θ ↦
    ((-(r * Real.sin θ) : ℝ) : ℂ) + ((r * Real.cos θ : ℝ) : ℂ) * Complex.I
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ B := by
    intro θ
    apply hsph
    rw [Metric.mem_sphere]
    have hsq : dist (γ θ) p ^ 2 = r ^ 2 := by
      rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
      simp only [γ, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      have hsc := Real.cos_sq_add_sin_sq θ
      nlinarith
    nlinarith [dist_nonneg (x := γ θ) (y := p)]
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt (φ ∘ γ) (fderiv ℝ φ (γ θ) (γ' θ)) θ := by
    intro θ
    have hre : HasDerivAt (fun t : ℝ ↦ ((p.re + r * Real.cos t : ℝ) : ℂ))
        ((-(r * Real.sin θ) : ℝ) : ℂ) θ := by
      have hc : HasDerivAt (fun t : ℝ ↦ p.re + r * Real.cos t) (-(r * Real.sin θ)) θ := by
        simpa [mul_neg] using ((Real.hasDerivAt_cos θ).const_mul r).const_add p.re
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hc
      exact h
    have him' : HasDerivAt (fun t : ℝ ↦ ((p.im + r * Real.sin t : ℝ) : ℂ) * Complex.I)
        (((r * Real.cos θ : ℝ) : ℂ) * Complex.I) θ := by
      have hs : HasDerivAt (fun t : ℝ ↦ p.im + r * Real.sin t) (r * Real.cos θ) θ := by
        simpa using ((Real.hasDerivAt_sin θ).const_mul r).const_add p.im
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hs).mul_const Complex.I
    have h3 : HasDerivAt γ (γ' θ) θ := hre.add him'
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ (γ θ)) (γ θ) :=
      ((hφ_c1.contDiffAt (hB_open.mem_nhds (hγ_mem θ))).differentiableAt one_ne_zero).hasFDerivAt
    exact hφ_at.comp_hasDerivAt θ h3
  have hγ_bound : ∀ θ : ℝ, ‖fderiv ℝ φ (γ θ) (γ' θ)‖ ≤ M_lip * r := by
    intro θ
    calc ‖fderiv ℝ φ (γ θ) (γ' θ)‖
        ≤ ‖fderiv ℝ φ (γ θ)‖ * ‖γ' θ‖ := (fderiv ℝ φ (γ θ)).le_opNorm _
      _ ≤ M_lip * r := by
          have hnorm : ‖γ' θ‖ = r := by
            have hsq : ‖γ' θ‖ ^ 2 = r ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]
              simp only [γ', Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                mul_zero, mul_one, sub_zero, add_zero]
              have hsc := Real.cos_sq_add_sin_sq θ
              nlinarith
            nlinarith [norm_nonneg (γ' θ)]
          rw [hnorm]
          exact mul_le_mul_of_nonneg_right (hφ_deriv (γ θ) (hγ_mem θ)) hr.le
  have harc_le : r * (Real.pi - 2 * α) ≤ 2 * (2 * h) := by
    let u : ℝ := Real.pi / 2 - α
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith
    have hu_le : u ≤ Real.pi / 2 := by dsimp [u]; linarith
    have hsin_u : Real.sin u = h / r := by
      dsimp [u]; rw [Real.sin_pi_div_two_sub, hcos_α]
    have hmul_sin : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu_nn hu_le
    rw [hsin_u] at hmul_sin
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hu_bd : u ≤ 2 * (h / r) := by
      have h1 : u ≤ (Real.pi / 2) * (h / r) := by
        have := mul_le_mul_of_nonneg_left hmul_sin (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        have hcancel : (Real.pi / 2) * ((2 / Real.pi) * u) = u := by field_simp [hpi_pos.ne']
        rwa [hcancel] at this
      have h2 : (Real.pi / 2) * (h / r) ≤ 2 * (h / r) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hh_pos.le hr.le)
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left hu_bd hr.le
    have hcancel : r * (2 * (h / r)) = 2 * h := by field_simp [hr.ne']
    rw [hcancel] at hmul
    have hlhs : r * (Real.pi - 2 * α) = 2 * (r * u) := by dsimp [u]; ring
    linarith
  have hγ_eval : ∀ θ : ℝ,
      γ θ = ((p.re + r * Real.cos θ : ℝ) : ℂ) + ((p.im + r * Real.sin θ : ℝ) : ℂ) * Complex.I :=
    fun _ ↦ rfl
  by_cases him_nn : 0 ≤ p.im
  · have hθ₁_le : -Real.pi + α ≤ -α := by linarith
    have hmvt := (convex_Icc (-Real.pi + α) (-α)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ ∘ γ) (f' := fun θ ↦ fderiv ℝ φ (γ θ) (γ' θ))
      (C := M_lip * r)
      (fun θ _ ↦ (hγ_deriv θ).hasDerivWithinAt)
      (fun θ _ ↦ hγ_bound θ)
      (left_mem_Icc.mpr hθ₁_le) (right_mem_Icc.mpr hθ₁_le)
    have h_end1 : γ (-Real.pi + α) = ((p.re - h : ℝ) : ℂ) := by
      rw [hγ_eval, show -Real.pi + α = -(Real.pi - α) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_sub, Real.sin_pi_sub, hcos_α, hsin_α, abs_of_nonneg him_nn]
      apply Complex.ext
      · simp; field_simp [hr.ne']; ring
      · simp; field_simp [hr.ne']; ring
    have h_end2 : γ (-α) = ((p.re + h : ℝ) : ℂ) := by
      rw [hγ_eval, Real.cos_neg, Real.sin_neg, hcos_α, hsin_α, abs_of_nonneg him_nn]
      apply Complex.ext
      · simp; field_simp [hr.ne']
      · simp; field_simp [hr.ne']; ring
    change ‖φ (γ (-α)) - φ (γ (-Real.pi + α))‖ ≤
      M_lip * r * ‖-α - (-Real.pi + α)‖ at hmvt
    rw [h_end1, h_end2, Real.norm_eq_abs,
      show -α - (-Real.pi + α) = Real.pi - 2 * α by ring,
      abs_of_nonneg (by linarith)] at hmvt
    calc ‖φ ((p.re + h : ℝ) : ℂ) - φ ((p.re - h : ℝ) : ℂ)‖
        ≤ M_lip * (r * (Real.pi - 2 * α)) := by linarith
      _ ≤ M_lip * (2 * (2 * h)) := mul_le_mul_of_nonneg_left harc_le hM
      _ = 2 * M_lip * (2 * h) := by ring
  · push Not at him_nn
    have hθ₁_le : α ≤ Real.pi - α := by linarith
    have hmvt := (convex_Icc α (Real.pi - α)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ ∘ γ) (f' := fun θ ↦ fderiv ℝ φ (γ θ) (γ' θ))
      (C := M_lip * r)
      (fun θ _ ↦ (hγ_deriv θ).hasDerivWithinAt)
      (fun θ _ ↦ hγ_bound θ)
      (left_mem_Icc.mpr hθ₁_le) (right_mem_Icc.mpr hθ₁_le)
    have h_end1 : γ α = ((p.re + h : ℝ) : ℂ) := by
      rw [hγ_eval, hcos_α, hsin_α, abs_of_neg him_nn]
      apply Complex.ext
      · simp; field_simp [hr.ne']
      · simp; field_simp [hr.ne']; ring
    have h_end2 : γ (Real.pi - α) = ((p.re - h : ℝ) : ℂ) := by
      rw [hγ_eval, Real.cos_pi_sub, Real.sin_pi_sub, hcos_α, hsin_α, abs_of_neg him_nn]
      apply Complex.ext
      · simp; field_simp [hr.ne']; ring
      · simp; field_simp [hr.ne']; ring
    change ‖φ (γ (Real.pi - α)) - φ (γ α)‖ ≤
      M_lip * r * ‖(Real.pi - α) - α‖ at hmvt
    rw [h_end1, h_end2, norm_sub_rev, Real.norm_eq_abs,
      show (Real.pi - α) - α = Real.pi - 2 * α by ring,
      abs_of_nonneg (by linarith)] at hmvt
    calc ‖φ ((p.re + h : ℝ) : ℂ) - φ ((p.re - h : ℝ) : ℂ)‖
        ≤ M_lip * (r * (Real.pi - 2 * α)) := by linarith
      _ ≤ M_lip * (2 * (2 * h)) := mul_le_mul_of_nonneg_left harc_le hM
      _ = 2 * M_lip * (2 * h) := by ring

/-- Real-segment case of the 2D punctured-disk path-detour Lipschitz bound: for `0 < L` with
`0, L ∈ B`, `‖φ L - φ 0‖ ≤ 2 * M_lip * L`. -/
private theorem norm_sub_le_two_mul_segment_of_punctured_ball
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c₀ : ℂ} {R' L : ℝ} (hL : 0 < L)
    (t : Finset ι) (p : ι → ℂ) (d : ι → ℝ)
    (hd : ∀ v ∈ t, 0 ≤ d v)
    (hpw : ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
      Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w)))
    (hball_in : ∀ v ∈ t, Metric.closedBall (p v) (d v) ⊆ Metric.ball c₀ R')
    (h0_in : (0 : ℂ) ∈ Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v))
    (hL_in : (L : ℂ) ∈ Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v))
    {φ : ℂ → E} {M_lip : ℝ} (hM : 0 ≤ M_lip)
    (hφ_c1 : ContDiffOn ℝ 1 φ (Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v)))
    (hφ_deriv : ∀ z ∈ Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v),
      ‖fderiv ℝ φ z‖ ≤ M_lip) :
    ‖φ (L : ℂ) - φ (0 : ℂ)‖ ≤ 2 * M_lip * L := by
  classical
  let B : Set ℂ := Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v)
  have hB_open : IsOpen B :=
    Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)
  have h0_not : ∀ v ∈ t, (0 : ℂ) ∉ Metric.closedBall (p v) (d v) :=
    fun v hv hm ↦ h0_in.2 (mem_biUnion hv hm)
  have hL_not : ∀ v ∈ t, (L : ℂ) ∉ Metric.closedBall (p v) (d v) :=
    fun v hv hm ↦ hL_in.2 (mem_biUnion hv hm)
  obtain ⟨ε, hε_pos, hε_in, hε_pw, hε_0, hε_L⟩ :=
    exists_inflated_disjoint_closedBalls t p d hd hpw hball_in h0_not hL_not
  let r : ι → ℝ := fun v ↦ d v + ε
  have hr_pos : ∀ v ∈ t, 0 < r v := fun v hv ↦ by dsimp [r]; linarith [hd v hv]
  have hsph_B : ∀ v ∈ t, Metric.sphere (p v) (r v) ⊆ B := by
    intro v hv z hz
    refine ⟨hε_in v hv (Metric.sphere_subset_closedBall hz), ?_⟩
    intro hzH
    obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp hzH
    by_cases hvw : w = v
    · subst hvw
      have h1 : dist z (p w) = d w + ε := Metric.mem_sphere.mp hz
      have h2 : dist z (p w) ≤ d w := Metric.mem_closedBall.mp hzw
      linarith
    · exact Set.disjoint_left.mp (hε_pw v hv w hwt (Ne.symm hvw))
        (Metric.sphere_subset_closedBall hz)
        (Metric.closedBall_subset_closedBall (show d w ≤ d w + ε by linarith) hzw)
  let h : ι → ℝ := fun v ↦ Real.sqrt (r v ^ 2 - (p v).im ^ 2)
  let a : ι → ℝ := fun v ↦ (p v).re - h v
  let b : ι → ℝ := fun v ↦ (p v).re + h v
  let t_act : Finset ι := t.filter fun v ↦ |(p v).im| < r v ∧ 0 < (p v).re ∧ (p v).re < L
  have hmem_axis : ∀ v ∈ t, ∀ x : ℝ,
      (x : ℂ) ∈ Metric.closedBall (p v) (r v) ↔
        |(p v).im| ≤ r v ∧ a v ≤ x ∧ x ≤ b v := by
    intro v hv x
    have hsq : dist (x : ℂ) (p v) ^ 2 = (x - (p v).re) ^ 2 + (p v).im ^ 2 := by
      rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hr_nn : 0 ≤ r v := (hr_pos v hv).le
    constructor
    · intro hx
      have hle : (x - (p v).re) ^ 2 + (p v).im ^ 2 ≤ r v ^ 2 := by
        rw [← hsq]
        have := Metric.mem_closedBall.mp hx
        nlinarith [dist_nonneg (x := (x : ℂ)) (y := p v)]
      have him_le : |(p v).im| ≤ r v := by
        rw [← sq_le_sq₀ (abs_nonneg _) hr_nn, sq_abs]
        nlinarith [sq_nonneg (x - (p v).re)]
      have hdiff_le : |x - (p v).re| ≤ h v := by
        dsimp [h]
        rw [← Real.sqrt_sq (abs_nonneg _)]
        apply Real.sqrt_le_sqrt
        rw [sq_abs]; linarith
      rw [abs_le] at hdiff_le
      exact ⟨him_le, by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    · rintro ⟨him_le, hax, hxb⟩
      rw [Metric.mem_closedBall]
      have hdiff_nn : 0 ≤ r v ^ 2 - (p v).im ^ 2 := by
        have := (sq_le_sq₀ (abs_nonneg _) hr_nn).mpr him_le
        rw [sq_abs] at this; linarith
      have habs : |x - (p v).re| ≤ h v := abs_le.mpr ⟨by dsimp [a] at hax; linarith,
        by dsimp [b] at hxb; linarith⟩
      have hle_sq : (x - (p v).re) ^ 2 ≤ r v ^ 2 - (p v).im ^ 2 := by
        have h1 : |x - (p v).re| ^ 2 ≤ h v ^ 2 := by
          nlinarith [abs_nonneg (x - (p v).re), Real.sqrt_nonneg (r v ^ 2 - (p v).im ^ 2)]
        rw [sq_abs, Real.sq_sqrt hdiff_nn] at h1
        exact h1
      nlinarith [dist_nonneg (x := (x : ℂ)) (y := p v)]
  have hact_bounds : ∀ v ∈ t_act, 0 < a v ∧ a v < b v ∧ b v < L := by
    intro v hv
    have ⟨hvt, him_lt, hre_gt, hre_lt⟩ := Finset.mem_filter.mp hv
    have hh_pos : 0 < h v := Real.sqrt_pos.mpr (by
      have := (sq_lt_sq₀ (abs_nonneg _) (hr_pos v hvt).le).mpr him_lt
      rw [sq_abs] at this; linarith)
    have ha_ne0 : ¬ (a v ≤ 0 ∧ 0 ≤ b v) := fun h0 ↦
      hε_0 v hvt ((hmem_axis v hvt 0).mpr ⟨him_lt.le, h0.1, h0.2⟩)
    have hb_neL : ¬ (a v ≤ L ∧ L ≤ b v) := fun hL' ↦
      hε_L v hvt ((hmem_axis v hvt L).mpr ⟨him_lt.le, hL'.1, hL'.2⟩)
    refine ⟨?_, by dsimp [a, b]; linarith, ?_⟩
    · by_contra hle; push Not at hle; exact ha_ne0 ⟨hle, by dsimp [b]; linarith⟩
    · by_contra hle; push Not at hle; exact hb_neL ⟨by dsimp [a]; linarith, hle⟩
  have hseg_in_ball : ∀ x : ℝ, 0 ≤ x → x ≤ L → (x : ℂ) ∈ Metric.ball c₀ R' := by
    intro x hx0 hxL
    have heq : (x : ℂ) = (1 - x / L) • (0 : ℂ) + (x / L) • (L : ℂ) := by
      simp [Complex.real_smul]; field_simp [hL.ne']
    rw [heq]
    exact convex_ball c₀ R' h0_in.1 hL_in.1
      (sub_nonneg.mpr ((div_le_one hL).mpr hxL)) (div_nonneg hx0 hL.le) (by ring)
  have hhit_act : ∀ v ∈ t, ∀ x : ℝ, 0 ≤ x → x ≤ L →
      (x : ℂ) ∈ Metric.closedBall (p v) (d v) → v ∈ t_act ∧ a v < x ∧ x < b v := by
    intro v hv x hx0 hxL hxv
    have hlt_r : dist (x : ℂ) (p v) < r v := by
      dsimp [r]; linarith [Metric.mem_closedBall.mp hxv]
    have hsq : (x - (p v).re) ^ 2 + (p v).im ^ 2 < r v ^ 2 := by
      have : dist (x : ℂ) (p v) ^ 2 = (x - (p v).re) ^ 2 + (p v).im ^ 2 := by
        rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [← this]
      nlinarith [dist_nonneg (x := (x : ℂ)) (y := p v)]
    have him_lt : |(p v).im| < r v := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (hr_pos v hv).le, sq_abs]
      nlinarith [sq_nonneg (x - (p v).re)]
    have hdiff_lt : |x - (p v).re| < h v := by
      dsimp [h]
      rw [← Real.sqrt_sq (abs_nonneg _)]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      rw [sq_abs]; linarith
    rw [abs_lt] at hdiff_lt
    have hax : a v < x := by dsimp [a]; linarith
    have hxb : x < b v := by dsimp [b]; linarith
    have hre_gt : 0 < (p v).re := by
      by_contra hle; push Not at hle
      have h0_in_r : (0 : ℂ) ∈ Metric.closedBall (p v) (r v) :=
        (hmem_axis v hv 0).mpr ⟨him_lt.le, by
          have : -(p v).re < h v := by linarith [hdiff_lt.2]
          dsimp [a]; linarith,
          by dsimp [b]; linarith⟩
      exact hε_0 v hv h0_in_r
    have hre_lt : (p v).re < L := by
      by_contra hle; push Not at hle
      have hL_in_r : (L : ℂ) ∈ Metric.closedBall (p v) (r v) :=
        (hmem_axis v hv L).mpr ⟨him_lt.le, by dsimp [a]; linarith, by
          have : h v ≥ (p v).re - L := by linarith [hdiff_lt.2]
          dsimp [b]; linarith⟩
      exact hε_L v hv hL_in_r
    exact ⟨Finset.mem_filter.mpr ⟨hv, him_lt, hre_gt, hre_lt⟩, hax, hxb⟩
  have hseg_bound : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ →
      (∀ x ∈ Icc x₁ x₂, (x : ℂ) ∈ B) →
      ‖φ (x₂ : ℂ) - φ (x₁ : ℂ)‖ ≤ 2 * M_lip * (x₂ - x₁) := by
    intro x₁ x₂ hle hsub
    have hderiv : ∀ x ∈ Icc x₁ x₂, HasDerivWithinAt (fun s : ℝ ↦ φ (s : ℂ))
        (fderiv ℝ φ (x : ℂ) 1) (Icc x₁ x₂) x := by
      intro x hx
      have h1 : HasFDerivAt φ (fderiv ℝ φ (x : ℂ)) (x : ℂ) :=
        ((hφ_c1.contDiffAt (hB_open.mem_nhds (hsub x hx))).differentiableAt one_ne_zero).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      exact (h1.comp_hasDerivAt x h2).hasDerivWithinAt
    have hbd : ∀ x ∈ Icc x₁ x₂, ‖fderiv ℝ φ (x : ℂ) 1‖ ≤ M_lip := by
      intro x hx
      calc ‖fderiv ℝ φ (x : ℂ) 1‖ ≤ ‖fderiv ℝ φ (x : ℂ)‖ * ‖(1 : ℂ)‖ :=
            (fderiv ℝ φ (x : ℂ)).le_opNorm 1
        _ = ‖fderiv ℝ φ (x : ℂ)‖ := by simp
        _ ≤ M_lip := hφ_deriv (x : ℂ) (hsub x hx)
    have hmvt := (convex_Icc x₁ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hmvt
    nlinarith [sub_nonneg.mpr hle]
  have hind : ∀ (n : ℕ) (s : Finset ι) (x₀ : ℝ),
      s.card = n → 0 ≤ x₀ → x₀ ≤ L →
      s ⊆ t_act →
      (∀ v ∈ s, x₀ ≤ a v) →
      (∀ v ∈ t_act, x₀ < b v → v ∈ s) →
      ‖φ (L : ℂ) - φ (x₀ : ℂ)‖ ≤ 2 * M_lip * (L - x₀) := by
    intro n
    induction n with
    | zero =>
      intro s x₀ hcard hx₀0 hx₀L _ _ hcov
      rw [Finset.card_eq_zero.mp hcard] at hcov
      refine hseg_bound hx₀L fun x hx ↦ ⟨hseg_in_ball x (hx₀0.trans hx.1) hx.2, ?_⟩
      intro hxH
      obtain ⟨v, hvt, hxv⟩ := mem_iUnion₂.mp hxH
      obtain ⟨hv_act, _, hxb⟩ := hhit_act v hvt x (hx₀0.trans hx.1) hx.2 hxv
      exact Finset.notMem_empty v (hcov v hv_act (lt_of_le_of_lt hx.1 hxb))
    | succ n ih =>
      intro s x₀ hcard hx₀0 hx₀L hs_sub hs_after hs_cov
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvs, hv_min⟩ := Finset.exists_min_image s a hs_ne
      have hv_act : v ∈ t_act := hs_sub hvs
      have ⟨hvt, him_lt, _, _⟩ := Finset.mem_filter.mp hv_act
      have ⟨_, hab_v, hbL_v⟩ := hact_bounds v hv_act
      have hxa : x₀ ≤ a v := hs_after v hvs
      have hpiece1 : ‖φ (a v : ℂ) - φ (x₀ : ℂ)‖ ≤ 2 * M_lip * (a v - x₀) := by
        refine hseg_bound hxa fun x hx ↦
          ⟨hseg_in_ball x (hx₀0.trans hx.1) (hx.2.trans (hab_v.trans hbL_v).le), ?_⟩
        intro hxH
        obtain ⟨w, hwt, hxw⟩ := mem_iUnion₂.mp hxH
        obtain ⟨hw_act, haw, hwb⟩ := hhit_act w hwt x (hx₀0.trans hx.1)
          (hx.2.trans (hab_v.trans hbL_v).le) hxw
        have hws : w ∈ s := hs_cov w hw_act (lt_of_le_of_lt hx.1 hwb)
        linarith [hv_min w hws, hx.2]
      have hpiece2 : ‖φ (b v : ℂ) - φ (a v : ℂ)‖ ≤ 2 * M_lip * (b v - a v) := by
        have harc := norm_sub_le_two_mul_chord_on_circle_arc hB_open hM hφ_c1 hφ_deriv
          (hr_pos v hvt) him_lt (hsph_B v hvt)
        have hba : 2 * h v = b v - a v := by dsimp [a, b]; ring
        change ‖φ ((p v).re + h v : ℝ) - φ ((p v).re - h v : ℝ)‖ ≤ 2 * M_lip * (b v - a v)
        rw [← hba]
        exact harc
      have hpiece3 : ‖φ (L : ℂ) - φ (b v : ℂ)‖ ≤ 2 * M_lip * (L - b v) := by
        refine ih (s.erase v) (b v) (by rw [Finset.card_erase_of_mem hvs, hcard]; omega)
          (by linarith) hbL_v.le ((Finset.erase_subset v s).trans hs_sub) ?_ ?_
        · intro w hw
          have ⟨hw_ne, hws⟩ := Finset.mem_erase.mp hw
          have hw_act : w ∈ t_act := hs_sub hws
          have ⟨hwt, him_w, _, _⟩ := Finset.mem_filter.mp hw_act
          have ⟨_, hab_w, _⟩ := hact_bounds w hw_act
          have hav_le : a v ≤ a w := hv_min w hws
          by_contra hlt; push Not at hlt
          have hmem_v : (a w : ℂ) ∈ Metric.closedBall (p v) (r v) :=
            (hmem_axis v hvt (a w)).mpr ⟨him_lt.le, hav_le, hlt.le⟩
          have hmem_w : (a w : ℂ) ∈ Metric.closedBall (p w) (r w) :=
            (hmem_axis w hwt (a w)).mpr ⟨him_w.le, le_rfl, hab_w.le⟩
          exact Set.disjoint_left.mp (hε_pw v hvt w hwt hw_ne.symm) hmem_v hmem_w
        · intro w hw_act hbw
          have hws : w ∈ s := hs_cov w hw_act (by linarith)
          have hw_ne : w ≠ v := fun heq ↦ by rw [heq] at hbw; exact lt_irrefl _ hbw
          exact Finset.mem_erase.mpr ⟨hw_ne, hws⟩
      calc ‖φ (L : ℂ) - φ (x₀ : ℂ)‖
          = ‖(φ (L : ℂ) - φ (b v : ℂ)) + ((φ (b v : ℂ) - φ (a v : ℂ)) +
              (φ (a v : ℂ) - φ (x₀ : ℂ)))‖ := by congr 1; abel
        _ ≤ ‖φ (L : ℂ) - φ (b v : ℂ)‖ + (‖φ (b v : ℂ) - φ (a v : ℂ)‖ +
              ‖φ (a v : ℂ) - φ (x₀ : ℂ)‖) :=
            (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ 2 * M_lip * (L - b v) + (2 * M_lip * (b v - a v) + 2 * M_lip * (a v - x₀)) :=
            add_le_add hpiece3 (add_le_add hpiece2 hpiece1)
        _ = 2 * M_lip * (L - x₀) := by ring
  have hres := hind t_act.card t_act 0 rfl le_rfl hL.le Subset.rfl
    (fun v hv ↦ (hact_bounds v hv).1.le) (fun _ hv _ ↦ hv)
  simpa using hres

/-- **2D punctured-disk path-detour Lipschitz bound**:
if `Ψ : P → E` is `C¹` on a 2D open ball `Metric.ball c₀ R'` minus finitely many
pairwise-disjoint interior closed balls `Metric.closedBall (p v) (d v)` (`0 ≤ d v`) and
satisfies `‖fderiv ℝ Ψ u‖ ≤ M_lip` everywhere on that punctured ball, then
`‖Ψ u₁ - Ψ u₂‖ ≤ 2 * M_lip * ‖u₁ - u₂‖` for all `u₁, u₂` in the punctured ball. -/
public theorem norm_sub_le_two_mul_of_punctured_ball
    {P E ι : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b_iso : P ≃ₗᵢ[ℝ] ℂ)
    {c₀ : P} {R' : ℝ} (_hR' : 0 < R')
    (t : Finset ι) (p : ι → P) (d : ι → ℝ)
    (hd : ∀ v ∈ t, 0 ≤ d v)
    (hpw : ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
      Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w)))
    (hball_in : ∀ v ∈ t, Metric.closedBall (p v) (d v) ⊆ Metric.ball c₀ R')
    {Ψ : P → E} {M_lip : ℝ} (hM_lip : 0 ≤ M_lip)
    (hΨ_c1 : ContDiffOn ℝ 1 Ψ (Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v)))
    (hΨ_deriv : ∀ u ∈ Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v),
      ‖fderiv ℝ Ψ u‖ ≤ M_lip) :
    ∀ u₁ ∈ Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v),
    ∀ u₂ ∈ Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v),
      ‖Ψ u₁ - Ψ u₂‖ ≤ 2 * M_lip * ‖u₁ - u₂‖ := by
  intro u₁ hu₁ u₂ hu₂
  by_cases heq : u₁ = u₂
  · subst heq; simp
  let L : ℝ := ‖u₂ - u₁‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
  let z₁ : ℂ := b_iso u₁
  let z₂ : ℂ := b_iso u₂
  have hz_norm : ‖z₂ - z₁‖ = L := by
    rw [← map_sub, b_iso.norm_map]
  let dir : ℂ := (z₂ - z₁) / (L : ℂ)
  have hdir_norm : ‖dir‖ = 1 := by
    simp [dir, hz_norm, abs_of_pos hL, hL.ne']
  have hdir_ne : dir ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hdir_norm; norm_num at hdir_norm
  let T : ℂ → P := fun w ↦ b_iso.symm (z₁ + w * dir)
  let T_inv : P → ℂ := fun u ↦ (b_iso u - z₁) / dir
  have hT_dist : ∀ w₁ w₂ : ℂ, dist (T w₁) (T w₂) = dist w₁ w₂ := by
    intro w₁ w₂
    simp only [T, dist_eq_norm, ← map_sub, b_iso.symm.norm_map]
    have hsub : z₁ + w₁ * dir - (z₁ + w₂ * dir) = (w₁ - w₂) * dir := by ring
    rw [hsub, norm_mul, hdir_norm, mul_one]
  have hT_inv_T : ∀ w : ℂ, T_inv (T w) = w := by
    intro w; simp [T, T_inv, hdir_ne]
  have hT_T_inv : ∀ u : P, T (T_inv u) = u := by
    intro u; simp [T, T_inv, div_mul_cancel₀ _ hdir_ne]
  let c₀' : ℂ := T_inv c₀
  let p' : ι → ℂ := fun v ↦ T_inv (p v)
  have hT_ball : ∀ w : ℂ, T w ∈ Metric.ball c₀ R' ↔ w ∈ Metric.ball c₀' R' := by
    intro w; simp only [Metric.mem_ball]; rw [← hT_dist w c₀', hT_T_inv]
  have hT_closed : ∀ (v : ι) (w : ℂ), T w ∈ Metric.closedBall (p v) (d v) ↔
      w ∈ Metric.closedBall (p' v) (d v) := by
    intro v w; simp only [Metric.mem_closedBall]; rw [← hT_dist w (p' v), hT_T_inv]
  let B : Set P := Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v)
  let B' : Set ℂ := Metric.ball c₀' R' \ ⋃ v ∈ t, Metric.closedBall (p' v) (d v)
  have hT_mem : ∀ w : ℂ, w ∈ B' ↔ T w ∈ B := by
    intro w
    simp only [B, B', Set.mem_sdiff, mem_iUnion₂, hT_ball, hT_closed]
  have hpw' : ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
      Disjoint (Metric.closedBall (p' v) (d v)) (Metric.closedBall (p' w) (d w)) := by
    intro v hv w hw hne
    refine Set.disjoint_left.mpr fun z hzv hzw ↦ ?_
    exact Set.disjoint_left.mp (hpw v hv w hw hne)
      ((hT_closed v z).mpr hzv) ((hT_closed w z).mpr hzw)
  have hball_in' : ∀ v ∈ t, Metric.closedBall (p' v) (d v) ⊆ Metric.ball c₀' R' := by
    intro v hv z hz
    exact (hT_ball z).mp (hball_in v hv ((hT_closed v z).mpr hz))
  have hT0 : T 0 = u₁ := by simp [T, z₁]
  have hTL : T (L : ℂ) = u₂ := by
    simp only [T, dir]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne'), add_sub_cancel]
    exact b_iso.symm_apply_apply u₂
  have hB_open : IsOpen B :=
    Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)
  let φ : ℂ → E := Ψ ∘ T
  have hT_c1 : ContDiff ℝ 1 T := by
    have haff : ContDiff ℝ 1 (fun w : ℂ ↦ z₁ + w * dir) :=
      contDiff_const.add (contDiff_id.mul contDiff_const)
    exact b_iso.symm.toContinuousLinearMap.contDiff.comp haff
  have hφ_c1 : ContDiffOn ℝ 1 φ B' :=
    hΨ_c1.comp hT_c1.contDiffOn (fun w hw ↦ (hT_mem w).mp hw)
  have hφ_deriv : ∀ w ∈ B', ‖fderiv ℝ φ w‖ ≤ M_lip := by
    intro w hw
    have hTw : T w ∈ B := (hT_mem w).mp hw
    let mulDir : ℂ →L[ℝ] ℂ :=
      { toFun := fun v ↦ v * dir
        map_add' := fun a b ↦ add_mul a b dir
        map_smul' := fun c a ↦ by simp [Complex.real_smul, mul_assoc]
        cont := continuous_id.mul continuous_const }
    let A_lin : ℂ →L[ℝ] P := b_iso.symm.toContinuousLinearMap.comp mulDir
    have hA_op : ‖A_lin‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      change ‖b_iso.symm (v * dir)‖ ≤ 1 * ‖v‖
      rw [b_iso.symm.norm_map, norm_mul, hdir_norm, mul_one, one_mul]
    have hT_fd : HasFDerivAt T A_lin w := by
      have h1 : HasFDerivAt (fun x : ℂ ↦ z₁ + x * dir) mulDir w := by
        simpa [mulDir] using mulDir.hasFDerivAt (x := w) |>.const_add z₁
      exact b_iso.symm.toContinuousLinearMap.hasFDerivAt.comp w h1
    have hΨ_fd : HasFDerivAt Ψ (fderiv ℝ Ψ (T w)) (T w) :=
      ((hΨ_c1.contDiffAt (hB_open.mem_nhds hTw)).differentiableAt one_ne_zero).hasFDerivAt
    rw [(hΨ_fd.comp w hT_fd).fderiv]
    calc ‖(fderiv ℝ Ψ (T w)).comp A_lin‖
        ≤ ‖fderiv ℝ Ψ (T w)‖ * ‖A_lin‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_lip * 1 := mul_le_mul (hΨ_deriv (T w) hTw) hA_op (norm_nonneg _) hM_lip
      _ = M_lip := mul_one _
  have hres := norm_sub_le_two_mul_segment_of_punctured_ball hL t p' d hd hpw' hball_in'
    ((hT_mem 0).mpr (hT0.symm ▸ hu₁)) ((hT_mem (L : ℂ)).mpr (hTL.symm ▸ hu₂))
    hM_lip hφ_c1 hφ_deriv
  dsimp [φ] at hres
  dsimp only [L] at hres
  rw [hT0, hTL, norm_sub_rev (Ψ u₂) (Ψ u₁)] at hres
  rwa [norm_sub_rev u₂ u₁] at hres

end PuncturedDiskLipschitz

/-! ## Section 2: 2D `normDet` Upper/Lower Helpers and Degree-1 Smooth Normal Lift -/

section DegreeOneNormalLift

private theorem le_normDet_of_lower_bound
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ X = 2)
    (L : X →L[ℝ] Y) {a : ℝ} (ha : 0 < a)
    (hlb : ∀ v : X, a * ‖v‖ ≤ ‖L v‖) :
    a ^ 2 ≤ L.toLinearMap.normDet := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  have hal : AntilipschitzWith 1 (a⁻¹ • L.toLinearMap) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, LinearMap.smul_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), le_inv_mul_iff₀ ha]
    exact hlb (u - v)
  let B := Metric.ball (0 : X) 1
  let μ : Measure X := μH[(Module.finrank ℝ X : ℝ)]
  have hp : 0 < μ B := Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hb := hal.le_hausdorffMeasure_image
    (show (0 : ℝ) ≤ (Module.finrank ℝ X : ℝ) by positivity) B
  rw [LinearMap.hausdorffMeasure_image, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hb
  have hl := (ENNReal.mul_le_mul_iff_left hp.ne'
    (measure_ball_ne_top (μ := μ) (x := 0) (r := 1))).mp ((one_mul (μ B)).le.trans hb)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (LinearMap.normDet_nonneg _),
    LinearMap.normDet_smul, hdim, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_pow,
    le_inv_mul_iff₀ (by positivity : 0 < a ^ 2), mul_one] at hl
  exact hl

private theorem normDet_le_sq_of_upper_bound
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ X = 2)
    (L : X →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (hub : ∀ v : X, ‖L v‖ ≤ C * ‖v‖) :
    L.toLinearMap.normDet ≤ C ^ 2 := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  have hlip : LipschitzWith C.toNNReal L.toLinearMap :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal C hC]
      exact hub (u - v)
  let B := Metric.ball (0 : X) 1
  let μ : Measure X := μH[(Module.finrank ℝ X : ℝ)]
  have hp : 0 < μ B := Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hfin : μ B ≠ ⊤ := measure_ball_ne_top
  have hb : ENNReal.ofReal L.toLinearMap.normDet * μ B ≤
      (C.toNNReal : ℝ≥0∞) ^ (Module.finrank ℝ X : ℝ) * μ B := by
    rw [← L.toLinearMap.hausdorffMeasure_image B]
    simpa [μ] using hlip.hausdorffMeasure_image_le
      (show (0 : ℝ) ≤ (Module.finrank ℝ X : ℝ) by positivity) B
  have hl := (ENNReal.mul_le_mul_iff_left hp.ne' hfin).mp hb
  have hrhs : (C.toNNReal : ℝ≥0∞) ^ (Module.finrank ℝ X : ℝ) = ENNReal.ofReal (C ^ 2) := by
    rw [hdim]
    simp only [Nat.cast_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_nnreal_eq]
    rw [Real.coe_toNNReal C hC, ← ENNReal.ofReal_pow hC]
  rw [hrhs] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hl

private theorem volume_punctured_ball_bounds
    {P ι : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (b_iso : P ≃ₗᵢ[ℝ] ℂ)
    {c₀ : P} {R' : ℝ} (hR' : 0 < R')
    (t : Finset ι) (p : ι → P) (d : ι → ℝ)
    (hd : ∀ v ∈ t, 0 ≤ d v)
    (hsum : (∑ v ∈ t, d v) ≤ R' / 100) :
    volume (b_iso '' ⋃ v ∈ t, Metric.closedBall (p v) (d v)) ≤
      ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) ∧
    ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) ≤
      volume (b_iso '' (Metric.ball c₀ R' \ ⋃ v ∈ t, Metric.closedBall (p v) (d v))) := by
  classical
  have hpi_coe : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
  have hvol_ball : volume (b_iso '' Metric.ball c₀ R') = ENNReal.ofReal (Real.pi * R' ^ 2) := by
    have himg : b_iso '' Metric.ball c₀ R' = Metric.ball (b_iso c₀) R' := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩; simpa [Metric.mem_ball, b_iso.isometry.dist_eq] using hu
      · intro hz
        refine ⟨b_iso.symm z, ?_, b_iso.apply_symm_apply z⟩
        rw [Metric.mem_ball, ← b_iso.isometry.dist_eq, b_iso.apply_symm_apply]
        exact Metric.mem_ball.mp hz
    rw [himg, Complex.volume_ball, hpi_coe, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hR'.le, mul_comm]
  have hvol_holes : volume (b_iso '' ⋃ v ∈ t, Metric.closedBall (p v) (d v)) ≤
      ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) := by
    have himg : b_iso '' ⋃ v ∈ t, Metric.closedBall (p v) (d v) =
        ⋃ v ∈ t, Metric.closedBall (b_iso (p v)) (d v) := by
      ext z; simp only [mem_image, mem_iUnion₂]
      constructor
      · rintro ⟨u, ⟨v, hv, huv⟩, rfl⟩
        exact ⟨v, hv, by simpa [Metric.mem_closedBall, b_iso.isometry.dist_eq] using huv⟩
      · rintro ⟨v, hv, hzv⟩
        refine ⟨b_iso.symm z, ⟨v, hv, ?_⟩, b_iso.apply_symm_apply z⟩
        rw [Metric.mem_closedBall, ← b_iso.isometry.dist_eq, b_iso.apply_symm_apply]
        exact Metric.mem_closedBall.mp hzv
    rw [himg]
    have hsq_sum : ∑ v ∈ t, d v ^ 2 ≤ (∑ v ∈ t, d v) ^ 2 := by
      revert hd
      refine Finset.induction_on t (by simp) fun a s ha ih hnn ↦ ?_
      have hnn_a : 0 ≤ d a := hnn a (Finset.mem_insert_self a s)
      have hnn_s : ∀ v ∈ s, 0 ≤ d v := fun v hv ↦ hnn v (Finset.mem_insert_of_mem hv)
      have hsum_s : 0 ≤ ∑ v ∈ s, d v := Finset.sum_nonneg hnn_s
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      nlinarith [ih hnn_s]
    calc volume (⋃ v ∈ t, Metric.closedBall (b_iso (p v)) (d v))
        ≤ ∑ v ∈ t, volume (Metric.closedBall (b_iso (p v)) (d v)) := measure_biUnion_finset_le t _
      _ = ∑ v ∈ t, ENNReal.ofReal (Real.pi * d v ^ 2) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [Complex.volume_closedBall, hpi_coe, ENNReal.ofReal_mul Real.pi_pos.le,
            ENNReal.ofReal_pow (hd v hv), mul_comm]
      _ = ENNReal.ofReal (∑ v ∈ t, Real.pi * d v ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun v _ ↦ by positivity]
      _ = ENNReal.ofReal (Real.pi * ∑ v ∈ t, d v ^ 2) := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hnn : 0 ≤ ∑ v ∈ t, d v := Finset.sum_nonneg hd
          have hsq : (∑ v ∈ t, d v) ^ 2 ≤ (R' / 100) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left (hsq_sum.trans hsq) Real.pi_pos.le
  refine ⟨hvol_holes, ?_⟩
  rw [Set.image_sdiff b_iso.injective]
  let A_set := b_iso '' Metric.ball c₀ R'
  let H_set := b_iso '' ⋃ v ∈ t, Metric.closedBall (p v) (d v)
  have hsub_vol : volume A_set ≤ volume (A_set \ H_set) + volume H_set :=
    (measure_mono fun x hx ↦ by by_cases h : x ∈ H_set; exact Or.inr h; exact Or.inl ⟨hx, h⟩).trans
      (measure_union_le _ _)
  have hadd_eq : ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) +
      ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) = ENNReal.ofReal (Real.pi * R' ^ 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hfin_h : volume H_set ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_holes
  have hle2 : ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) + volume H_set ≤
      volume (A_set \ H_set) + volume H_set :=
    (add_le_add_right hvol_holes _).trans ((hadd_eq.trans hvol_ball.symm).le.trans hsub_vol)
  exact (ENNReal.add_le_add_iff_right hfin_h).mp hle2

private theorem lintegral_retracted_fiber_card_le
    {M E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E)
    (hSmooth : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (P₀ : Submodule ℝ E) (b_iso : P₀ ≃ₗᵢ[ℝ] ℂ)
    {t_ret : Set E} (ht_ret : IsOpen t_ret)
    {q_ret : E → E} (hq_smooth : ContDiffOn ℝ ∞ q_ret t_ret)
    {U_h : Set M} (hU_open : IsOpen U_h)
    (hU_sub_t : U_h ⊆ S.position ⁻¹' t_ret)
    (hRet_norm : ∀ x ∈ U_h, ‖fderiv ℝ q_ret (S.position x) - P₀.starProjection‖ ≤ 1 / 32) :
    let p_h : M → ℂ := fun x ↦ b_iso (P₀.orthogonalProjectionOnto (q_ret (S.position x)))
    (∫⁻ y : ℂ, (ENat.card ↥{x ∈ U_h | p_h x = y} : ℝ≥0∞)) ≤
      ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) * S.area U_h := by
  classical
  intro p_h
  let c := Complex.equivRealProdCLM
  let π_c : E →L[ℝ] ℂ :=
    b_iso.toContinuousLinearEquiv.toContinuousLinearMap.comp P₀.orthogonalProjectionOnto
  let A (i : ℕ) : Set M := U_h ∩ disjointed (fun j ↦ (S.charts j).source) i
  let B (i : ℕ) : Set Plane := S.inverse i ⁻¹' A i ∩ (S.charts i).target
  let m (i : ℕ) (y : ℂ) : ℝ≥0∞ := (ENat.card ↥{z ∈ B i | p_h (S.inverse i z) = y} : ℝ≥0∞)
  have hU_src (i : ℕ) : MeasurableSet (S.charts i).source := (S.charts i).open_source.measurableSet
  have hA (i : ℕ) : MeasurableSet (A i) :=
    hU_open.measurableSet.inter (MeasurableSet.disjointed hU_src i)
  have hSub (i : ℕ) : A i ⊆ (S.charts i).source :=
    inter_subset_right.trans (disjointed_subset _ i)
  have hAll : (⋃ i, A i) = U_h := by
    have hCov : (⋃ i, (S.charts i).source) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (S.cover x)
    simp only [A, ← inter_iUnion, iUnion_disjointed, hCov, inter_univ]
  have hDisj : Pairwise (Disjoint on A) :=
    pairwise_disjoint_mono (disjoint_disjointed _) (fun _ ↦ inter_subset_right)
  have hB (i : ℕ) : MeasurableSet (B i) :=
    ((S.inverseMeasurable i) (hA i)).inter (S.charts i).open_target.measurableSet
  have hLocal (i : ℕ) : AEMeasurable (m i) volume ∧
      (∫⁻ y : ℂ, m i y) ≤ ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) * S.area (A i) := by
    let V : Set Plane := (S.charts i).target
    let W_i : Set Plane := V ∩ (S.charts i).symm ⁻¹' U_h
    have hW_open : IsOpen W_i :=
      (S.charts i).isOpen_inter_preimage_symm hU_open
    have hB_sub_W : B i ⊆ W_i := fun z ⟨hzA, hzV⟩ ↦
      ⟨hzV, by change (S.charts i).symm z ∈ U_h; rw [← S.inverse_eq i hzV]; exact hzA.1⟩
    let F : Plane → E := S.position ∘ (S.charts i).symm
    let F_inv : Plane → E := S.position ∘ S.inverse i
    let g_i : Plane → ℂ := π_c ∘ q_ret ∘ F
    have hF_smooth : ContDiffOn ℝ ∞ F V := by
      intro z hz
      have h1 : ContMDiffAt IP IP ∞ (S.charts i).symm z :=
        (S.chartSmooth i).contMDiffAt ((S.charts i).open_target.mem_nhds hz)
      have h2 : ContMDiffAt IP 𝓘(ℝ, E) ∞ S.position ((S.charts i).symm z) := hSmooth.contMDiffAt
      exact (h2.comp z h1).contDiffAt.contDiffWithinAt
    have hg_smooth : ContDiffOn ℝ 1 g_i W_i := by
      refine (π_c.contDiff.contDiffOn.comp
        ((hq_smooth.of_le (by simp)).comp ((hF_smooth.of_le (by simp)).mono inter_subset_left)
          (fun z hz ↦ hU_sub_t hz.2)) (fun _ _ ↦ mem_univ _))
    let W' : Set ℂ := c ⁻¹' W_i
    let B' : Set ℂ := c ⁻¹' B i
    let g' : ℂ → ℂ := g_i ∘ c
    have hW' : IsOpen W' := hW_open.preimage c.continuous
    have hB' : MeasurableSet B' := (hB i).preimage c.continuous.measurable
    have hg' : ContDiffOn ℝ 1 g' W' :=
      hg_smooth.comp c.toContinuousLinearMap.contDiff.contDiffOn (fun _ h ↦ h)
    obtain ⟨hCount', hEq'⟩ := lintegral_abs_det_eq_lintegral_extended_fiber_card volume g'
      hW' hg' hB' (preimage_mono hB_sub_W)
    have hCard_eq (y : ℂ) : ENat.card ↥{w ∈ B' | g' w = y} =
        ENat.card ↥{z ∈ B i | p_h (S.inverse i z) = y} := by
      let eqv : ↥{w ∈ B' | g' w = y} ≃ ↥{z ∈ B i | p_h (S.inverse i z) = y} :=
        { toFun := fun w ↦ ⟨c w, w.property.1, by
            have hcw := w.property.2
            change p_h (S.inverse i (c w)) = y
            change π_c (q_ret (S.position ((S.charts i).symm (c w)))) = y at hcw
            rw [S.inverse_eq i w.property.1.2]
            exact hcw⟩
          invFun := fun z ↦ ⟨c.symm z,
            by simpa [B', mem_preimage, c.apply_symm_apply] using z.property.1,
            by
              have hcz := z.property.2
              change π_c (q_ret (S.position ((S.charts i).symm (c (c.symm z))))) = y
              rw [c.apply_symm_apply, ← S.inverse_eq i z.property.1.2]
              exact hcz⟩
          left_inv := fun w ↦ Subtype.ext (c.symm_apply_apply w)
          right_inv := fun z ↦ Subtype.ext (c.apply_symm_apply z) }
      exact ENat.card_congr eqv
    have hM_i : AEMeasurable (m i) volume :=
      hCount'.congr (.of_forall fun y ↦ congrArg ENat.toENNReal (hCard_eq y))
    let ν : Measure Plane := (volume : Measure Plane).withDensity (coareaAreaDensity F_inv V)
    have hArea := congrArg (fun μ : Measure M ↦ μ (A i)) (S.area_chart i)
    rw [Measure.restrict_apply (hA i), inter_eq_left.mpr (hSub i),
      Measure.map_apply (S.inverseMeasurable i) (hA i)] at hArea
    have hAreaB : ν (B i) = S.area (A i) := by
      have hν : ν.restrict V = ν := by
        unfold ν coareaAreaDensity
        rw [withDensity_indicator (S.charts i).open_target.measurableSet,
          restrict_withDensity (S.charts i).open_target.measurableSet,
          Measure.restrict_restrict_of_subset Subset.rfl]
      exact (Measure.restrict_apply' (μ := ν) (S.charts i).open_target.measurableSet).symm.trans
        ((congrArg (fun ρ : Measure Plane ↦ ρ (S.inverse i ⁻¹' A i)) hν).trans hArea.symm)
    refine ⟨hM_i, ?_⟩
    have h1 := hEq' (1 : ℂ → ℝ≥0∞) measurable_const
    simp only [Pi.one_apply, mul_one] at h1
    have hsum_eq : (∫⁻ y : ℂ, m i y) =
        ∫⁻ w in B', ENNReal.ofReal |(fderiv ℝ g' w).det| := by
      rw [h1]
      exact lintegral_congr fun y ↦ congrArg ENat.toENNReal (hCard_eq y).symm
    have hpt_bound : ∀ w ∈ B', ENNReal.ofReal |(fderiv ℝ g' w).det| ≤
        ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) *
          coareaAreaDensity F_inv V (c w) := by
      intro w hw
      have hzV : c w ∈ V := hw.2
      have hzU : S.inverse i (c w) ∈ U_h := hw.1.1
      have hF_ev : F =ᶠ[𝓝 (c w)] F_inv := by
        filter_upwards [(S.charts i).open_target.mem_nhds hzV] with z hz
        change S.position ((S.charts i).symm z) = S.position (S.inverse i z)
        rw [S.inverse_eq i hz]
      have hF_at : HasFDerivAt F (fderiv ℝ F_inv (c w)) (c w) := by
        rw [← hF_ev.fderiv_eq]
        exact ((hF_smooth.contDiffAt ((S.charts i).open_target.mem_nhds hzV)).differentiableAt
          (by decide)).hasFDerivAt
      have hFc_at : HasFDerivAt (F ∘ c)
          ((fderiv ℝ F_inv (c w)).comp c.toContinuousLinearMap) w :=
        hF_at.comp w c.toContinuousLinearMap.hasFDerivAt
      have hq_mem : F (c w) ∈ t_ret := by
        rw [show F (c w) = S.position (S.inverse i (c w)) from by
          dsimp [F]; rw [S.inverse_eq i hzV]]
        exact hU_sub_t hzU
      have hq_at : HasFDerivAt q_ret (fderiv ℝ q_ret (S.position (S.inverse i (c w)))) (F (c w)) := by
        rw [show S.position (S.inverse i (c w)) = F (c w) from by
          dsimp [F]; rw [S.inverse_eq i hzV]]
        exact ((hq_smooth.contDiffAt (ht_ret.mem_nhds hq_mem)).differentiableAt (by decide)).hasFDerivAt
      have hg'_fd : fderiv ℝ g' w =
          (π_c.comp (fderiv ℝ q_ret (S.position (S.inverse i (c w))))).comp
            ((fderiv ℝ F_inv (c w)).comp c.toContinuousLinearMap) := by
        have hcomp := (π_c.hasFDerivAt.comp w (hq_at.comp w hFc_at)).fderiv
        simpa [g', g_i, Function.comp_assoc, ContinuousLinearMap.comp_assoc] using hcomp
      let L : ℂ →L[ℝ] E := (fderiv ℝ F_inv (c w)).comp c.toContinuousLinearMap
      let T : Submodule ℝ E := L.toLinearMap.range
      let R_op : E →L[ℝ] E := fderiv ℝ q_ret (S.position (S.inverse i (c w)))
      let M_op : T →L[ℝ] ℂ := (π_c.comp R_op).comp T.subtypeL
      have hL_inj : Injective L := by
        intro u v huv
        exact c.injective (S.injective_position_fderiv i hzV huv)
      have hT_dim : Module.finrank ℝ T = 2 := by
        rw [LinearMap.finrank_range_of_inj hL_inj, Complex.finrank_real_complex]
      have hdet_eq : |(fderiv ℝ g' w).det| = M_op.toLinearMap.normDet * L.toLinearMap.normDet := by
        rw [hg'_fd, ← LinearMap.normDet_eq_abs_det]
        let L_to_T : ℂ →ₗ[ℝ] T := L.toLinearMap.rangeRestrict
        have hcomp_eq : ((π_c.comp R_op).comp L).toLinearMap = M_op.toLinearMap ∘ₗ L_to_T := rfl
        rw [hcomp_eq, LinearMap.normDet_comp_of_finrank_eq _ _ (by rw [Complex.finrank_real_complex, hT_dim])]
        congr 1
        have h1 := L_to_T.normDet_sq_eq_det_gram Complex.orthonormalBasisOneI
        have h2 := L.toLinearMap.normDet_sq_eq_det_gram Complex.orthonormalBasisOneI
        have hsq : L_to_T.normDet ^ 2 = L.toLinearMap.normDet ^ 2 := h1.trans h2.symm
        nlinarith [L_to_T.normDet_nonneg, L.toLinearMap.normDet_nonneg]
      have hM_ub : ∀ v : T, ‖M_op v‖ ≤ (33 / 32 : ℝ) * ‖v‖ := by
        intro v
        have hR_err : ‖(R_op - P₀.starProjection) (v : E)‖ ≤ (1 / 32 : ℝ) * ‖(v : E)‖ :=
          ((R_op - P₀.starProjection).le_opNorm (v : E)).trans
            (mul_le_mul_of_nonneg_right (hRet_norm _ hzU) (norm_nonneg _))
        calc ‖M_op v‖ = ‖b_iso (P₀.orthogonalProjectionOnto (R_op (v : E)))‖ := rfl
          _ = ‖P₀.orthogonalProjectionOnto (R_op (v : E))‖ := b_iso.norm_map _
          _ ≤ ‖R_op (v : E)‖ := Submodule.norm_orthogonalProjectionOnto_apply_le P₀ _
          _ = ‖P₀.starProjection (v : E) + (R_op - P₀.starProjection) (v : E)‖ := by
              congr 1; simp
          _ ≤ ‖P₀.starProjection (v : E)‖ + ‖(R_op - P₀.starProjection) (v : E)‖ :=
              norm_add_le _ _
          _ ≤ ‖(v : E)‖ + (1 / 32 : ℝ) * ‖(v : E)‖ :=
              add_le_add (Submodule.norm_starProjection_apply_le P₀ _) hR_err
          _ = (33 / 32 : ℝ) * ‖v‖ := by change _ = (33 / 32 : ℝ) * ‖(v : E)‖; ring
      have hM_nd : M_op.toLinearMap.normDet ≤ (33 / 32 : ℝ) ^ 2 :=
        normDet_le_sq_of_upper_bound hT_dim M_op (by norm_num) hM_ub
      have hGram : L.toLinearMap.normDet =
          Huisken1990.surfaceDensity F_inv (![(1, 0), (0, 1)] : Fin 2 → Plane) (c w) := by
        have h1 : L.toLinearMap.normDet =
            Real.sqrt (Matrix.gram ℝ (fun j ↦ L (Complex.orthonormalBasisOneI j))).det := by
          rw [← Real.sqrt_sq L.toLinearMap.normDet_nonneg]
          exact congrArg Real.sqrt
            (L.toLinearMap.normDet_sq_eq_det_gram Complex.orthonormalBasisOneI)
        rw [h1]
        have hframe : ∀ j : Fin 2, c (Complex.orthonormalBasisOneI j) =
            (![(1, 0), (0, 1)] : Fin 2 → Plane) j := fun j ↦ by
          rw [Complex.coe_orthonormalBasisOneI]
          fin_cases j <;> simp [c, Complex.equivRealProdCLM_apply]
        have harg : (fun j ↦ L (Complex.orthonormalBasisOneI j)) =
            (fun j ↦ fderiv ℝ F_inv (c w) ((![(1, 0), (0, 1)] : Fin 2 → Plane) j)) :=
          funext fun j ↦ congrArg (fderiv ℝ F_inv (c w)) (hframe j)
        rw [harg]; rfl
      rw [hdet_eq, hGram, ENNReal.ofReal_mul (LinearMap.normDet_nonneg _)]
      simp only [coareaAreaDensity, indicator_of_mem hzV]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hM_nd) _
    have hTransfer := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (coareaAreaDensity F_inv V) (B i)
    have hν_B : ν (B i) = ∫⁻ w in B', coareaAreaDensity F_inv V (c w) := by
      rw [show ν (B i) = ∫⁻ z in B i, coareaAreaDensity F_inv V z from
        withDensity_apply _ (hB i)]
      exact hTransfer.symm
    calc (∫⁻ y : ℂ, m i y)
        = ∫⁻ w in B', ENNReal.ofReal |(fderiv ℝ g' w).det| := hsum_eq
      _ ≤ ∫⁻ w in B', ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) *
            coareaAreaDensity F_inv V (c w) := setLIntegral_mono' hB' hpt_bound
      _ = ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) * ν (B i) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hν_B]
      _ = ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) * S.area (A i) := by rw [hAreaB]
  have hCard (i : ℕ) (y : ℂ) :
      ENat.card ↥{z ∈ B i | p_h (S.inverse i z) = y} = ENat.card ↥{x ∈ A i | p_h x = y} := by
    let a := S.charts i
    have hInv (x : M) (hx : x ∈ A i) : S.inverse i (a x) = x :=
      (S.inverse_eq i (a.map_source (hSub i hx))).trans (a.left_inv (hSub i hx))
    let eqv : ↥{z ∈ B i | p_h (S.inverse i z) = y} ≃ ↥{x ∈ A i | p_h x = y} :=
      { toFun := fun z ↦ ⟨S.inverse i z, z.property.1.1, z.property.2⟩
        invFun := fun x ↦ ⟨a x,
          ⟨by rw [mem_preimage, hInv x x.property.1]; exact x.property.1,
           a.map_source (hSub i x.property.1)⟩,
          by rw [hInv x x.property.1]; exact x.property.2⟩
        left_inv := fun z ↦ Subtype.ext (by
          change a (S.inverse i z) = (z : Plane)
          rw [S.inverse_eq i z.property.1.2, a.right_inv z.property.1.2])
        right_inv := fun x ↦ Subtype.ext (hInv x x.property.1) }
    exact ENat.card_congr eqv
  have hSum (y : ℂ) : (ENat.card ↥{x ∈ U_h | p_h x = y} : ℝ≥0∞) = ∑' i, m i y := by
    let D_set (i : ℕ) := {x ∈ A i | p_h x = y}
    have hD : (⋃ i, D_set i) = {x ∈ U_h | p_h x = y} := by
      change (⋃ i, A i ∩ p_h ⁻¹' {y}) = U_h ∩ p_h ⁻¹' {y}
      rw [← iUnion_inter, hAll]
    have hDD : Pairwise (Disjoint on D_set) :=
      pairwise_disjoint_mono hDisj (fun _ _ hx ↦ hx.1)
    simp only [m, hCard, ← ENNReal.tsum_one, ← hD]
    exact tsum_iUnion (t := D_set) (f := fun _ : M ↦ (1 : ℝ≥0∞))
      (fun i _ j _ hij ↦ hDD hij)
  calc (∫⁻ y : ℂ, (ENat.card ↥{x ∈ U_h | p_h x = y} : ℝ≥0∞))
      = ∑' i, ∫⁻ y : ℂ, m i y := by simp_rw [hSum]; exact lintegral_tsum fun i ↦ (hLocal i).1
    _ ≤ ∑' i, ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) * S.area (A i) :=
        tsum_le_tsum fun i ↦ (hLocal i).2
    _ = ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) * S.area U_h := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hDisj hA, hAll]

set_option maxHeartbeats 600000 in
/-- **Degree-1 smooth normal lift on a punctured 2D disk**:
given a degree-1 orthogonal-projection covering `g₀` over the punctured disk `B_both` inside
`U_low ⊆ D.compSet i₀ k`, together with a smooth local normal retraction `(U_ret, t_ret, r_ret)`
satisfying small normal-fiber tilt (`≤ 1 / 16`), small retraction-derivative error (`≤ 1 / 32`),
small shift `‖h_k z - g₀ z‖ < R' / 8`, frontier avoidance, and the embedded area upper bound,
produces a smooth globally injective local diffeomorphism `Φ_α : D.atlas.manifold → M`
inverting `r_ret ∘ (S (D.diag k)).position` on `W_α \ B_set_α`. -/
public theorem exists_smooth_normal_lift_on_punctured_ball
    {M E ι : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (k : ℕ) (i₀ : D.atlas.ι)
    (e₀ : Fin 2 → E) (he₀ : Orthonormal ℝ e₀)
    (b_iso : Submodule.span ℝ (range e₀) ≃ₗᵢ[ℝ] ℂ)
    (hSmooth : ContMDiff IP 𝓘(ℝ, E) ∞ (S (D.diag k)).position)
    {U_ret : Set D.atlas.manifold} {t_ret : Set E}
    (ht_ret_open : IsOpen t_ret)
    {r_ret : E → D.atlas.manifold}
    (hr_ret_smooth : ContMDiffOn 𝓘(ℝ, E) IP ∞ r_ret t_ret)
    (hr_ret_norm : ∀ z ∈ t_ret, r_ret z ∈ U_ret ∧
      z - D.atlas.immersion (r_ret z) ∈ TauCeti.normalSubspace IP D.atlas.immersion (r_ret z))
    {c₀ : Submodule.span ℝ (range e₀)} {R' : ℝ} (hR' : 0 < R')
    (e_φ₀ : OpenPartialHomeomorph D.atlas.manifold (Submodule.span ℝ (range e₀)))
    (_he_src : e_φ₀.source ⊆ U_ret)
    (he_eq : EqOn e_φ₀ ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ D.atlas.immersion)
      e_φ₀.source)
    (hball_tgt : Metric.ball c₀ R' ⊆ e_φ₀.target)
    {U_low : Set M} (hU_low_open : IsOpen U_low)
    (hU_low_comp : U_low ⊆ D.compSet i₀ k)
    (hCl_comp : IsCompact (closure U_low))
    (hCl_sub_t : closure U_low ⊆ (S (D.diag k)).position ⁻¹' t_ret)
    (hTilt_low : ∀ z ∈ U_low, (S (D.diag k)).gaussTilt e₀ (1 / 256) z < 1 / 64)
    (hr_in_e : ∀ z ∈ U_low, r_ret ((S (D.diag k)).position z) ∈ e_φ₀.source)
    (hNorm_tilt : ∀ z ∈ U_low,
      ∀ n ∈ TauCeti.normalSubspace IP D.atlas.immersion (r_ret ((S (D.diag k)).position z)),
        ‖(Submodule.span ℝ (range e₀)).orthogonalProjectionOnto n‖ ≤ (1 / 16) * ‖n‖)
    (hRet_deriv : ∀ z ∈ U_low,
      ‖fderiv ℝ (D.atlas.immersion ∘ r_ret) ((S (D.diag k)).position z) -
        (Submodule.span ℝ (range e₀)).starProjection‖ ≤ 1 / 32)
    (t_both : Finset ι)
    (p_both : ι → Submodule.span ℝ (range e₀))
    (d_both : ι → ℝ)
    (hd_both : ∀ v ∈ t_both, 0 ≤ d_both v)
    (hpw : ∀ v ∈ t_both, ∀ w ∈ t_both, v ≠ w →
      Disjoint (Metric.closedBall (p_both v) (d_both v)) (Metric.closedBall (p_both w) (d_both w)))
    (hball_in : ∀ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) ⊆ Metric.ball c₀ R')
    (hsum_both : (∑ v ∈ t_both, d_both v) ≤ R' / 100)
    (_hCov_g : IsCoveringMapOn
      (U_low.domRestrict ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘
        (S (D.diag k)).position))
      (Metric.ball c₀ R' \ ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)))
    (hCard_g : ∀ w ∈ Metric.ball c₀ R' \ ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v),
      (U_low ∩ ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘
        (S (D.diag k)).position) ⁻¹' {w}).Finite ∧
      Nat.card ↥(U_low ∩ ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘
        (S (D.diag k)).position) ⁻¹' {w}) = 1)
    (hShift : ∀ z ∈ U_low,
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ (S (D.diag k)).position) z ∈
        Metric.ball c₀ R' \ ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) →
      ‖((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ D.atlas.immersion ∘ r_ret ∘
          (S (D.diag k)).position) z -
        ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ (S (D.diag k)).position) z‖ <
        R' / 8)
    (hDisj_fr_h : Disjoint
      (((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ D.atlas.immersion ∘ r_ret ∘
          (S (D.diag k)).position) '' frontier U_low)
      (Metric.ball c₀ R' \ ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)))
    {x₀ : E}
    (hInBall_h : ∀ z ∈ U_low,
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ D.atlas.immersion ∘ r_ret ∘
          (S (D.diag k)).position) z ∈
        Metric.ball c₀ R' \ ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) →
      (S (D.diag k)).position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R'))
    (hArea_emb : ∀ s ∈ Ioc (0 : ℝ) ((51 / 50 : ℝ) * R'),
      (S (D.diag k)).area.real (D.compSet i₀ k ∩ (S (D.diag k)).position ⁻¹' Metric.ball x₀ s) <
        Real.pi * (1 + 1 / 8) * s ^ 2) :
    let W_α : Set D.atlas.manifold := e_φ₀.source ∩ e_φ₀ ⁻¹' Metric.ball c₀ R'
    let B_set_α : Set D.atlas.manifold :=
      e_φ₀.symm '' (⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v))
    ∃ Φ_α : D.atlas.manifold → M,
      IsOpen W_α ∧
      IsClosed B_set_α ∧
      B_set_α ⊆ W_α ∧
      (∀ y ∈ W_α \ B_set_α,
        Φ_α y ∈ U_low ∧
        Φ_α y ∈ D.compSet i₀ k ∧
        r_ret ((S (D.diag k)).position (Φ_α y)) = y) ∧
      ContMDiffOn IP IP ∞ Φ_α (W_α \ B_set_α) ∧
      InjOn Φ_α (W_α \ B_set_α) ∧
      ∀ y ∈ W_α \ B_set_α, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
        y ∈ e_y.source ∧ e_y.source ⊆ W_α \ B_set_α ∧
        EqOn e_y Φ_α e_y.source ∧ ContMDiffOn IP IP ∞ e_y e_y.source := by
  classical
  let Sk := S (D.diag k)
  let P₀ := Submodule.span ℝ (range e₀)
  let π₀ : E →L[ℝ] P₀ := P₀.orthogonalProjectionOnto
  let g₀ : M → P₀ := π₀ ∘ Sk.position
  let q_ret : E → E := D.atlas.immersion ∘ r_ret
  let h_k : M → P₀ := π₀ ∘ q_ret ∘ Sk.position
  let H_both : Set P₀ := ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)
  let B_both : Set P₀ := Metric.ball c₀ R' \ H_both
  let W_α : Set D.atlas.manifold := e_φ₀.source ∩ e_φ₀ ⁻¹' Metric.ball c₀ R'
  let B_set_α : Set D.atlas.manifold := e_φ₀.symm '' H_both
  have hdim_P₀ : Module.finrank ℝ P₀ = 2 := by
    rw [b_iso.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  have hB_open : IsOpen B_both :=
    Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)
  have hB_conn : IsPreconnected B_both :=
    isPreconnected_ball_sdiff_disjoint_closedBalls hdim_P₀.ge c₀ hR' t_both p_both d_both
      hd_both hpw hball_in
  have ⟨hvol_holes, hvol_B⟩ := volume_punctured_ball_bounds (c₀ := c₀) b_iso hR' t_both p_both d_both
    hd_both hsum_both
  have hB_ne : B_both.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [show B_both = Metric.ball c₀ R' \ ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) from rfl] at hemp
    rw [hemp, image_empty, measure_empty] at hvol_B
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (hpos.trans_le hvol_B).false
  -- Basic geometric properties of `W_α` and `B_set_α`.
  have hW_open : IsOpen W_α :=
    e_φ₀.continuousOn.isOpen_inter_preimage e_φ₀.open_source Metric.isOpen_ball
  have hH_sub_ball : H_both ⊆ Metric.ball c₀ R' := iUnion₂_subset hball_in
  have hH_sub_tgt : H_both ⊆ e_φ₀.target := hH_sub_ball.trans hball_tgt
  have hH_comp : IsCompact H_both :=
    t_both.isCompact_biUnion fun v _ ↦ ProperSpace.isCompact_closedBall (p_both v) (d_both v)
  have hB_set_closed : IsClosed B_set_α :=
    (hH_comp.image_of_continuousOn (e_φ₀.continuousOn_symm.mono hH_sub_tgt)).isClosed
  have hB_set_sub_W : B_set_α ⊆ W_α := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨e_φ₀.map_target (hH_sub_tgt hu), ?_⟩
    change e_φ₀ (e_φ₀.symm u) ∈ Metric.ball c₀ R'
    rw [e_φ₀.right_inv (hH_sub_tgt hu)]
    exact hH_sub_ball hu
  have hW_sdiff_map : ∀ y ∈ W_α \ B_set_α, e_φ₀ y ∈ B_both := by
    intro y ⟨⟨hys, hyb⟩, hyB⟩
    refine ⟨hyb, fun hyH ↦ hyB ⟨e_φ₀ y, hyH, e_φ₀.left_inv hys⟩⟩
  -- Tilt norm bound helper for `z ∈ U_low`.
  let T_plane : SurfacePlane E :=
    ⟨P₀.starProjection, P₀, hdim_P₀, rfl⟩
  have hT_fix : ∀ j : Fin 2, T_plane.val (e₀ j) = e₀ j := fun j ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨j, rfl⟩)
  have htilt_err : ∀ z ∈ U_low, ∀ x : E,
      ‖(Sk.tangentPlane z).val x - P₀.starProjection x‖ ≤ (5 / 32 : ℝ) * ‖x‖ := by
    intro z hz x
    have h := (norm_sub_le_of_gaussTiltScore_lt he₀ hT_fix
      (by norm_num : (0 : ℝ) < 1 / 256) (hTilt_low z hz) x).2
    have hconst : 8 * ((1 / 64 : ℝ) + 1 / 256) = 5 / 32 := by norm_num
    simpa only [T_plane, hconst] using h
  -- Smoothness of `q_ret` on `t_ret`.
  have hq_smooth : ContDiffOn ℝ ∞ q_ret t_ret := by
    intro z hz
    have h1 : ContMDiffAt 𝓘(ℝ, E) IP ∞ r_ret z := hr_ret_smooth.contMDiffAt (ht_ret_open.mem_nhds hz)
    have h2 : ContMDiffAt IP 𝓘(ℝ, E) ∞ D.atlas.immersion (r_ret z) :=
      D.atlas.contMDiff_immersion.contMDiffAt
    exact (h2.comp z h1).contDiffAt.contDiffWithinAt
  -- Step A: Construct global smooth right-inverse `σ : P₀ → M` of `g₀` over `B_both`.
  have huniq_g : ∀ w ∈ B_both, ∃! z : M, z ∈ U_low ∧ g₀ z = w := by
    intro w hw
    obtain ⟨hFin, hcard⟩ := hCard_g w hw
    let _ : Finite ↥(U_low ∩ g₀ ⁻¹' {w}) := hFin
    obtain ⟨⟨z, hzU, hzw⟩⟩ := (Nat.card_pos_iff.mp (by rw [hcard]; norm_num)).1
    refine ⟨z, ⟨hzU, hzw⟩, fun z' ⟨hz'U, hz'w⟩ ↦ ?_⟩
    have hinj := (Nat.card_eq_one_iff_exists.mp hcard).choose_spec
    exact congrArg Subtype.val
      ((hinj ⟨z', hz'U, hz'w⟩).trans (hinj ⟨z, hzU, hzw⟩).symm)
  obtain ⟨w_def, hw_def⟩ := hB_ne
  let z_def : M := (huniq_g w_def hw_def).choose
  have hz_def_mem : z_def ∈ U_low := (huniq_g w_def hw_def).choose_spec.1.1
  let σ : P₀ → M := fun w ↦ if hw : w ∈ B_both then (huniq_g w hw).choose else z_def
  have hσ_mem : ∀ w ∈ B_both, σ w ∈ U_low := fun w hw ↦ by
    dsimp [σ]; rw [dite_eq_left hw]; exact (huniq_g w hw).choose_spec.1.1
  have hσ_right : ∀ w ∈ B_both, g₀ (σ w) = w := fun w hw ↦ by
    dsimp [σ]; rw [dite_eq_left hw]; exact (huniq_g w hw).choose_spec.1.2
  have hσ_uniq : ∀ w ∈ B_both, ∀ z ∈ U_low, g₀ z = w → σ w = z := fun w hw z hz hzw ↦ by
    dsimp [σ]; rw [dite_eq_left hw]
    exact ((huniq_g w hw).choose_spec.2 z ⟨hz, hzw⟩).symm
  have hTilt_cond : 2 * Real.sqrt ((1 / 64 : ℝ) ^ 2 + 2 * (1 / 256) * (1 / 64)) < 1 := by
    have h1 : (1 / 64 : ℝ) ^ 2 + 2 * (1 / 256) * (1 / 64) < (1 / 2 : ℝ) ^ 2 := by norm_num
    have h2 : Real.sqrt ((1 / 64 : ℝ) ^ 2 + 2 * (1 / 256) * (1 / 64)) < 1 / 2 :=
      (Real.sqrt_lt_sqrt (by norm_num) h1).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  have hσ_smooth : ContMDiffOn 𝓘(ℝ, P₀) IP ∞ σ B_both := by
    intro w hw
    let z := σ w
    have hzU : z ∈ U_low := hσ_mem w hw
    obtain ⟨idx, hidx⟩ := Sk.cover z
    let cM := Sk.charts idx
    let G : Plane → P₀ := π₀ ∘ Sk.position ∘ cM.symm
    let U_dom : Set Plane := cM.target ∩ cM.symm ⁻¹' U_low ∩ G ⁻¹' B_both
    have hG_smooth : ContDiffOn ℝ ∞ G cM.target := by
      intro x hx
      have h1 : ContMDiffAt IP IP ∞ cM.symm x :=
        (Sk.chartSmooth idx).contMDiffAt (cM.open_target.mem_nhds hx)
      have h2 : ContMDiffAt IP 𝓘(ℝ, E) ∞ Sk.position (cM.symm x) := hSmooth.contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, P₀) ∞ π₀ (Sk.position (cM.symm x)) :=
        π₀.contDiff.contMDiff.contMDiffAt
      exact (h3.comp x (h2.comp x h1)).contDiffAt.contDiffWithinAt
    have hU_dom_open : IsOpen U_dom := by
      have h1 : IsOpen (cM.target ∩ cM.symm ⁻¹' U_low) := cM.isOpen_inter_preimage_symm hU_low_open
      exact (hG_smooth.continuousOn.mono inter_subset_left).isOpen_inter_preimage h1 hB_open
    have hcz_mem : cM z ∈ U_dom := by
      refine ⟨⟨cM.map_source hidx, ?_⟩, ?_⟩
      · change cM.symm (cM z) ∈ U_low; rwa [cM.left_inv hidx]
      · change π₀ (Sk.position (cM.symm (cM z))) ∈ B_both
        rw [cM.left_inv hidx]; change g₀ (σ w) ∈ B_both; rwa [hσ_right w hw]
    have hG_inj : Injective (fderiv ℝ G (cM z)) := by
      have hev : G =ᶠ[𝓝 (cM z)] π₀ ∘ (Sk.position ∘ Sk.inverse idx) := by
        filter_upwards [cM.open_target.mem_nhds (cM.map_source hidx)] with x hx
        change π₀ (Sk.position (cM.symm x)) = π₀ (Sk.position (Sk.inverse idx x))
        rw [Sk.inverse_eq idx hx]
      rw [hev.fderiv_eq]
      exact Sk.injective_fderiv_projection_of_gaussTilt_le he₀
        (by norm_num : (0 : ℝ) < 1 / 256) hTilt_cond hidx (hTilt_low z hzU).le
    have hG_inv : (fderiv ℝ G (cM z)).IsInvertible := by
      have hRank : Module.finrank ℝ Plane = Module.finrank ℝ P₀ := by
        rw [hdim_P₀]; simp [Module.finrank_prod]
      exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ G (cM z)).toLinearMap hG_inj
        hRank).toContinuousLinearEquiv, rfl⟩
    obtain ⟨b_loc, hbz, hb_sub, hb_eq, _, hb_symm⟩ :=
      exists_contDiffOn_projection_inverse_chart (by simp) hU_dom_open
        (hG_smooth.mono (inter_subset_left.trans inter_subset_left)) hcz_mem hG_inv
    have hGw : G (cM z) = w := by
      change π₀ (Sk.position (cM.symm (cM z))) = w
      rw [cM.left_inv hidx]; exact hσ_right w hw
    have hw_tgt : w ∈ b_loc.target := by
      have := b_loc.map_source hbz; rwa [hb_eq, hGw] at this
    have hσ_ev : σ =ᶠ[𝓝 w] cM.symm ∘ b_loc.symm := by
      filter_upwards [b_loc.open_target.mem_nhds hw_tgt] with u hu
      have hbu : b_loc.symm u ∈ U_dom := hb_sub (b_loc.map_target hu)
      have hGu : G (b_loc.symm u) = u := by
        have := b_loc.right_inv hu; rwa [hb_eq] at this
      exact hσ_uniq u (hGu ▸ hbu.2) (cM.symm (b_loc.symm u)) hbu.1.2 hGu
    have h1 : ContDiffAt ℝ ∞ b_loc.symm w := hb_symm.contDiffAt (b_loc.open_target.mem_nhds hw_tgt)
    have h2 : ContMDiffAt IP IP ∞ cM.symm (b_loc.symm w) :=
      (Sk.chartSmooth idx).contMDiffAt (cM.open_target.mem_nhds (hb_sub (b_loc.map_target hw_tgt)).1.1)
    exact ((h2.comp w h1.contMDiffAt).congr_of_eventuallyEq hσ_ev).contMDiffWithinAt
  -- Smoothness and derivative bounds of `Ψ := Sk.position ∘ σ` and `F := h_k ∘ σ`.
  let Ψ : P₀ → E := Sk.position ∘ σ
  let F : P₀ → P₀ := h_k ∘ σ
  have hΨ_smooth : ContDiffOn ℝ ∞ Ψ B_both := by
    intro u hu
    have h1 : ContMDiffAt 𝓘(ℝ, P₀) IP ∞ σ u := hσ_smooth.contMDiffAt (hB_open.mem_nhds hu)
    have h2 : ContMDiffAt IP 𝓘(ℝ, E) ∞ Sk.position (σ u) := hSmooth.contMDiffAt
    exact (h2.comp u h1).contDiffAt.contDiffWithinAt
  have hΨ_deriv : ∀ u ∈ B_both, ‖fderiv ℝ Ψ u‖ ≤ 32 / 27 := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hzU : σ u ∈ U_low := hσ_mem u hu
    obtain ⟨idx, hidx⟩ := Sk.cover (σ u)
    let cM := Sk.charts idx
    have hσ_ev : σ =ᶠ[𝓝 u] cM.symm ∘ (cM ∘ σ) := by
      have hcont : ContinuousAt σ u := (hσ_smooth.contMDiffAt (hB_open.mem_nhds hu)).continuousAt
      filter_upwards [hcont.preimage_mem_nhds (cM.open_source.mem_nhds hidx)] with w hw
      change σ w = cM.symm (cM (σ w))
      exact (cM.left_inv hw).symm
    have hψ_at : DifferentiableAt ℝ (cM ∘ σ) u := by
      have hψ_cd : ContDiffAt ℝ ∞ (cM ∘ σ) u := by
          let G : Plane → P₀ := π₀ ∘ Sk.position ∘ cM.symm
          let U_dom : Set Plane := cM.target ∩ cM.symm ⁻¹' U_low ∩ G ⁻¹' B_both
          have hG_smooth : ContDiffOn ℝ ∞ G cM.target := by
            intro x hx
            have ha := (Sk.chartSmooth idx).contMDiffAt (cM.open_target.mem_nhds hx)
            have hb := hSmooth.contMDiffAt (x := cM.symm x)
            have hc := (π₀.contDiff (n := ∞)).contMDiff.contMDiffAt (x := Sk.position (cM.symm x))
            exact (hc.comp x (hb.comp x ha)).contDiffAt.contDiffWithinAt
          have hU_dom_open : IsOpen U_dom :=
            (hG_smooth.continuousOn.mono inter_subset_left).isOpen_inter_preimage
              (cM.isOpen_inter_preimage_symm hU_low_open) hB_open
          have hcz_mem : cM (σ u) ∈ U_dom :=
            ⟨⟨cM.map_source hidx, by change cM.symm (cM (σ u)) ∈ U_low; rwa [cM.left_inv hidx]⟩,
             by change π₀ (Sk.position (cM.symm (cM (σ u)))) ∈ B_both
                rw [cM.left_inv hidx]; change g₀ (σ u) ∈ B_both; rwa [hσ_right u hu]⟩
          have hG_inj : Injective (fderiv ℝ G (cM (σ u))) := by
            have hev : G =ᶠ[𝓝 (cM (σ u))] π₀ ∘ (Sk.position ∘ Sk.inverse idx) := by
              filter_upwards [cM.open_target.mem_nhds (cM.map_source hidx)] with x hx
              change π₀ (Sk.position (cM.symm x)) = π₀ (Sk.position (Sk.inverse idx x))
              rw [Sk.inverse_eq idx hx]
            rw [hev.fderiv_eq]
            exact Sk.injective_fderiv_projection_of_gaussTilt_le he₀
              (by norm_num : (0 : ℝ) < 1 / 256) hTilt_cond hidx (hTilt_low (σ u) hzU).le
          have hRank : Module.finrank ℝ Plane = Module.finrank ℝ P₀ := by
            rw [hdim_P₀]; simp [Module.finrank_prod]
          have hG_inv : (fderiv ℝ G (cM (σ u))).IsInvertible :=
            ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ G (cM (σ u))).toLinearMap hG_inj
              hRank).toContinuousLinearEquiv, rfl⟩
          obtain ⟨b_loc, hbz, hb_sub, hb_eq, _, hb_symm⟩ :=
            exists_contDiffOn_projection_inverse_chart (by simp) hU_dom_open
              (hG_smooth.mono (inter_subset_left.trans inter_subset_left)) hcz_mem hG_inv
          have hGu : G (cM (σ u)) = u := by
            change π₀ (Sk.position (cM.symm (cM (σ u)))) = u
            rw [cM.left_inv hidx]; exact hσ_right u hu
          have hu_tgt : u ∈ b_loc.target := by
            have := b_loc.map_source hbz; rwa [hb_eq, hGu] at this
          have hcomp_ev : (cM ∘ σ) =ᶠ[𝓝 u] b_loc.symm := by
            filter_upwards [b_loc.open_target.mem_nhds hu_tgt] with w hw
            have hbw : b_loc.symm w ∈ U_dom := hb_sub (b_loc.map_target hw)
            have hGw : G (b_loc.symm w) = w := by
              have := b_loc.right_inv hw; rwa [hb_eq] at this
            have hσw : σ w = cM.symm (b_loc.symm w) :=
              hσ_uniq w (hGw ▸ hbw.2) (cM.symm (b_loc.symm w)) hbw.1.2 hGw
            change cM (σ w) = b_loc.symm w
            rw [hσw, cM.right_inv hbw.1.1]
          exact (hb_symm.contDiffAt (b_loc.open_target.mem_nhds hu_tgt)).congr_of_eventuallyEq hcomp_ev
      exact hψ_cd.differentiableAt (by decide)
    have hF_inv_fd : HasFDerivAt (Sk.position ∘ Sk.inverse idx)
        (fderiv ℝ (Sk.position ∘ Sk.inverse idx) (cM (σ u))) (cM (σ u)) :=
      ((Sk.smooth idx).contDiffAt (cM.open_target.mem_nhds (cM.map_source hidx))).differentiableAt
        (by decide) |>.hasFDerivAt
    have hΨ_ev : Ψ =ᶠ[𝓝 u] (Sk.position ∘ Sk.inverse idx) ∘ (cM ∘ σ) := by
      filter_upwards [hσ_ev, (hσ_smooth.contMDiffAt (hB_open.mem_nhds hu)).continuousAt.preimage_mem_nhds
        (cM.open_source.mem_nhds hidx)] with w hw1 hw2
      change Sk.position (σ w) = Sk.position (Sk.inverse idx (cM (σ w)))
      rw [Sk.inverse_eq idx (cM.map_source hw2), cM.left_inv hw2]
    have hΨ_fd : fderiv ℝ Ψ u =
        (fderiv ℝ (Sk.position ∘ Sk.inverse idx) (cM (σ u))).comp (fderiv ℝ (cM ∘ σ) u) := by
      rw [hΨ_ev.fderiv_eq, (hF_inv_fd.comp u hψ_at.hasFDerivAt).fderiv]
    let Lv := fderiv ℝ Ψ u v
    have hLv_mem : Lv ∈ LinearMap.range (fderiv ℝ (Sk.position ∘ Sk.inverse idx) (cM (σ u))).toLinearMap :=
      ⟨fderiv ℝ (cM ∘ σ) u v, by change _ = fderiv ℝ Ψ u v; rw [hΨ_fd]; rfl⟩
    have hproj_Lv : P₀.starProjection Lv = (v : E) := by
      have hid_ev : (π₀ ∘ Ψ) =ᶠ[𝓝 u] id := by
        filter_upwards [hB_open.mem_nhds hu] with w hw
        exact hσ_right w hw
      have hfd_id : π₀.comp (fderiv ℝ Ψ u) = ContinuousLinearMap.id ℝ P₀ := by
        have hΨ_at : HasFDerivAt Ψ (fderiv ℝ Ψ u) u :=
          ((hΨ_smooth.contDiffAt (hB_open.mem_nhds hu)).differentiableAt (by decide)).hasFDerivAt
        exact ((π₀.hasFDerivAt.comp u hΨ_at).unique ((hasFDerivAt_id u).congr_of_eventuallyEq hid_ev))
      have hπLv : π₀ Lv = v := DFunLike.congr_fun hfd_id v
      rw [← hπLv]
      rfl
    have hT_Lv : (Sk.tangentPlane (σ u)).val Lv = Lv := by
      rw [Sk.tangentPlane_val_eq_chart_range_starProjection hidx]
      exact Submodule.starProjection_eq_self_iff.mpr hLv_mem
    have herr := htilt_err (σ u) hzU Lv
    rw [hT_Lv, hproj_Lv] at herr
    have htri : ‖Lv‖ - ‖(v : E)‖ ≤ ‖Lv - (v : E)‖ := norm_sub_norm_le Lv (v : E)
    change ‖Lv‖ ≤ (32 / 27 : ℝ) * ‖(v : E)‖
    linarith
  have hΨ_lip : ∀ u₁ ∈ B_both, ∀ u₂ ∈ B_both, ‖Ψ u₁ - Ψ u₂‖ ≤ 2 * (32 / 27 : ℝ) * ‖u₁ - u₂‖ :=
    norm_sub_le_two_mul_of_punctured_ball b_iso hR' t_both p_both d_both hd_both hpw hball_in
      (by norm_num) (hΨ_smooth.of_le (by simp)) hΨ_deriv
  -- Step B: Prove `InjOn F B_both` using the punctured-disk Lipschitz bound and normal-fiber tilt.
  have hF_inj : InjOn F B_both := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hr_in₁ : r_ret (Ψ u₁) ∈ e_φ₀.source := hr_in_e (σ u₁) (hσ_mem u₁ hu₁)
    have hr_in₂ : r_ret (Ψ u₂) ∈ e_φ₀.source := hr_in_e (σ u₂) (hσ_mem u₂ hu₂)
    have hφ_eq : e_φ₀ (r_ret (Ψ u₁)) = e_φ₀ (r_ret (Ψ u₂)) := by
      rw [he_eq hr_in₁, he_eq hr_in₂]
      exact heq
    have hr_eq : r_ret (Ψ u₁) = r_ret (Ψ u₂) := e_φ₀.injOn hr_in₁ hr_in₂ hφ_eq
    have ht₁ : Ψ u₁ ∈ t_ret := hCl_sub_t (subset_closure (hσ_mem u₁ hu₁))
    have ht₂ : Ψ u₂ ∈ t_ret := hCl_sub_t (subset_closure (hσ_mem u₂ hu₂))
    have hn₁ : Ψ u₁ - D.atlas.immersion (r_ret (Ψ u₁)) ∈
        TauCeti.normalSubspace IP D.atlas.immersion (r_ret (Ψ u₁)) := (hr_ret_norm _ ht₁).2
    have hn₂ : Ψ u₂ - D.atlas.immersion (r_ret (Ψ u₁)) ∈
        TauCeti.normalSubspace IP D.atlas.immersion (r_ret (Ψ u₁)) := by
      rw [hr_eq]; exact (hr_ret_norm _ ht₂).2
    have hdiff_mem : Ψ u₁ - Ψ u₂ ∈
        TauCeti.normalSubspace IP D.atlas.immersion (r_ret (Ψ u₁)) := by
      have hsub := Submodule.sub_mem _ hn₁ hn₂
      rwa [show (Ψ u₁ - D.atlas.immersion (r_ret (Ψ u₁))) -
        (Ψ u₂ - D.atlas.immersion (r_ret (Ψ u₁))) = Ψ u₁ - Ψ u₂ by abel] at hsub
    have hproj_diff : π₀ (Ψ u₁ - Ψ u₂) = u₁ - u₂ := by
      rw [map_sub]; change g₀ (σ u₁) - g₀ (σ u₂) = u₁ - u₂
      rw [hσ_right u₁ hu₁, hσ_right u₂ hu₂]
    have hnt := hNorm_tilt (σ u₁) (hσ_mem u₁ hu₁) (Ψ u₁ - Ψ u₂) hdiff_mem
    rw [hproj_diff] at hnt
    have hlip := hΨ_lip u₁ hu₁ u₂ hu₂
    have hnorm_zero : ‖u₁ - u₂‖ = 0 := by linarith [norm_nonneg (u₁ - u₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  -- Step C: Show `∃ u ∈ B_both, F u ∈ B_both` via Jacobian area lower bound on `A_mid`.
  have hF_smooth : ContDiffOn ℝ ∞ F B_both :=
    π₀.contDiff.contDiffOn.comp
      (hq_smooth.comp hΨ_smooth (fun u hu ↦ hCl_sub_t (subset_closure (hσ_mem u hu))))
      (fun _ _ ↦ mem_univ _)
  have hF_hit : ∃ z ∈ U_low, h_k z ∈ B_both := by
    let A_mid : Set P₀ := B_both ∩ Metric.ball c₀ (R' / 2)
    have hA_mid_eq : A_mid = Metric.ball c₀ (R' / 2) \ H_both := by
      ext u; constructor
      · rintro ⟨⟨_, huH⟩, hub⟩; exact ⟨hub, huH⟩
      · rintro ⟨hub, huH⟩; exact ⟨⟨Metric.ball_subset_ball (by linarith) hub, huH⟩, hub⟩
    have hA_mid_meas : MeasurableSet A_mid := hB_open.measurableSet.inter Metric.isOpen_ball.measurableSet
    have hA_mid_vol : ENNReal.ofReal ((2499 / 10000 : ℝ) * Real.pi * R' ^ 2) ≤
        volume (b_iso '' A_mid) := by
      rw [hA_mid_eq, Set.image_sdiff b_iso.injective]
      have hpi_coe : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
        rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
      have hvol_mid : volume (b_iso '' Metric.ball c₀ (R' / 2)) =
          ENNReal.ofReal (Real.pi * (R' / 2) ^ 2) := by
        have himg : b_iso '' Metric.ball c₀ (R' / 2) = Metric.ball (b_iso c₀) (R' / 2) := by
          ext z; constructor
          · rintro ⟨u, hu, rfl⟩; simpa [Metric.mem_ball, b_iso.isometry.dist_eq] using hu
          · intro hz
            refine ⟨b_iso.symm z, ?_, b_iso.apply_symm_apply z⟩
            rw [Metric.mem_ball, ← b_iso.isometry.dist_eq, b_iso.apply_symm_apply]
            exact Metric.mem_ball.mp hz
        rw [himg, Complex.volume_ball, hpi_coe, ENNReal.ofReal_mul Real.pi_pos.le,
          ENNReal.ofReal_pow (by positivity), mul_comm]
      have hsub_v : volume (b_iso '' Metric.ball c₀ (R' / 2)) ≤
          volume ((b_iso '' Metric.ball c₀ (R' / 2)) \ (b_iso '' H_both)) +
            volume (b_iso '' H_both) :=
        (measure_mono fun x hx ↦ by
          by_cases h : x ∈ b_iso '' H_both; exact Or.inr h; exact Or.inl ⟨hx, h⟩).trans
          (measure_union_le _ _)
      have hadd_eq : ENNReal.ofReal ((2499 / 10000 : ℝ) * Real.pi * R' ^ 2) +
          ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) =
          ENNReal.ofReal (Real.pi * (R' / 2) ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      have hfin_h : volume (b_iso '' H_both) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_holes
      exact (ENNReal.add_le_add_iff_right hfin_h).mp
        ((add_le_add_right hvol_holes _).trans ((hadd_eq.trans hvol_mid.symm).le.trans hsub_v))
    have hF_mid_sub : F '' A_mid ⊆ Metric.ball c₀ R' := by
      rintro _ ⟨u, ⟨huB, hu_mid⟩, rfl⟩
      rw [Metric.mem_ball]
      have hsh : dist (F u) u < R' / 8 := by
        rw [dist_eq_norm]
        have h1 := hShift (σ u) (hσ_mem u huB) (by change g₀ (σ u) ∈ B_both; rwa [hσ_right u huB])
        change ‖h_k (σ u) - g₀ (σ u)‖ < R' / 8 at h1
        rwa [hσ_right u huB] at h1
      linarith [dist_triangle (F u) u c₀, Metric.mem_ball.mp hu_mid]
    by_contra hnone
    push Not at hnone
    have hF_in_H : F '' A_mid ⊆ H_both := by
      rintro _ ⟨u, hu, rfl⟩
      by_contra hnotH
      exact hnone (σ u) (hσ_mem u hu.1) ⟨hF_mid_sub ⟨u, hu, rfl⟩, hnotH⟩
    let f_C : ℂ → ℂ := b_iso ∘ F ∘ b_iso.symm
    let U_C : Set ℂ := b_iso '' B_both
    let S_C : Set ℂ := b_iso '' A_mid
    let H_C : Set ℂ := b_iso '' H_both
    have hU_C_open : IsOpen U_C := b_iso.toHomeomorph.isOpenMap B_both hB_open
    have hS_C_meas : MeasurableSet S_C := b_iso.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA_mid_meas
    have hH_C_meas : MeasurableSet H_C :=
      (hH_comp.image b_iso.continuous).isClosed.measurableSet
    have hf_C_c1 : ContDiffOn ℝ 1 f_C U_C :=
      b_iso.toContinuousLinearMap.contDiff.contDiffOn.comp
        ((hF_smooth.of_le (by simp)).comp b_iso.symm.toContinuousLinearMap.contDiff.contDiffOn
          (by rintro _ ⟨u, hu, rfl⟩; simpa using hu))
        (fun _ _ ↦ mem_univ _)
    obtain ⟨_, hArea_C⟩ := lintegral_abs_det_eq_lintegral_extended_fiber_card volume f_C
      hU_C_open hf_C_c1 hS_C_meas (image_mono inter_subset_left)
    let w_ind : ℂ → ℝ≥0∞ := H_C.indicator 1
    have hEq_ind := hArea_C w_ind (measurable_const.indicator hH_C_meas)
    have hlhs : ENNReal.ofReal (3 / 4 : ℝ) * volume S_C ≤
        ∫⁻ z in S_C, ENNReal.ofReal |(fderiv ℝ f_C z).det| * w_ind (f_C z) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hS_C_meas fun z hz ↦ ?_
      obtain ⟨u, hu, rfl⟩ := hz
      have hfu_H : f_C (b_iso u) ∈ H_C := by
        refine ⟨F u, hF_in_H ⟨u, hu, rfl⟩, ?_⟩
        dsimp only [f_C, Function.comp_apply]
        rw [b_iso.symm_apply_apply]
      rw [show w_ind (f_C (b_iso u)) = 1 from indicator_of_mem hfu_H _, mul_one]
      apply ENNReal.ofReal_le_ofReal
      have huB : u ∈ B_both := hu.1
      have hΨ_at : HasFDerivAt Ψ (fderiv ℝ Ψ u) u :=
        ((hΨ_smooth.contDiffAt (hB_open.mem_nhds huB)).differentiableAt (by decide)).hasFDerivAt
      have hq_at : HasFDerivAt q_ret (fderiv ℝ q_ret (Ψ u)) (Ψ u) :=
        ((hq_smooth.contDiffAt (ht_ret_open.mem_nhds
          (hCl_sub_t (subset_closure (hσ_mem u huB))))).differentiableAt (by decide)).hasFDerivAt
      have hF_fd : fderiv ℝ F u = (π₀.comp (fderiv ℝ q_ret (Ψ u))).comp (fderiv ℝ Ψ u) := by
        have := (π₀.hasFDerivAt.comp u (hq_at.comp u hΨ_at)).fderiv
        simpa [F, h_k, Ψ, Function.comp_assoc, ContinuousLinearMap.comp_assoc] using this
      have hid_ev : (π₀ ∘ Ψ) =ᶠ[𝓝 u] id := by
        filter_upwards [hB_open.mem_nhds huB] with w hw
        exact hσ_right w hw
      have hπΨ : π₀.comp (fderiv ℝ Ψ u) = ContinuousLinearMap.id ℝ P₀ :=
        (π₀.hasFDerivAt.comp u hΨ_at).unique ((hasFDerivAt_id u).congr_of_eventuallyEq hid_ev)
      have hF_lb : ∀ v : P₀, (26 / 27 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ F u v‖ := by
        intro v
        have hπ_eq : π₀ (P₀.starProjection (fderiv ℝ Ψ u v)) = v := by
          have : P₀.starProjection (fderiv ℝ Ψ u v) = (π₀ (fderiv ℝ Ψ u v) : E) := rfl
          rw [this]
          have h1 : π₀ (fderiv ℝ Ψ u v) = v := DFunLike.congr_fun hπΨ v
          rw [h1]; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
        have hdiff : fderiv ℝ F u v - v =
            π₀ ((fderiv ℝ q_ret (Ψ u) - P₀.starProjection) (fderiv ℝ Ψ u v)) := by
          rw [hF_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            sub_apply, map_sub, hπ_eq]
        have herr : ‖fderiv ℝ F u v - v‖ ≤ (1 / 27 : ℝ) * ‖v‖ := by
          calc ‖fderiv ℝ F u v - v‖
              = ‖π₀ ((fderiv ℝ q_ret (Ψ u) - P₀.starProjection) (fderiv ℝ Ψ u v))‖ := by rw [hdiff]
            _ ≤ ‖(fderiv ℝ q_ret (Ψ u) - P₀.starProjection) (fderiv ℝ Ψ u v)‖ :=
                Submodule.norm_orthogonalProjectionOnto_apply_le P₀ _
            _ ≤ ‖fderiv ℝ q_ret (Ψ u) - P₀.starProjection‖ * ‖fderiv ℝ Ψ u v‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (1 / 32 : ℝ) * ((32 / 27 : ℝ) * ‖v‖) := by
                refine mul_le_mul (hRet_deriv (σ u) (hσ_mem u huB)) ?_ (norm_nonneg _) (by norm_num)
                exact ((fderiv ℝ Ψ u).le_opNorm v).trans
                  (mul_le_mul_of_nonneg_right (hΨ_deriv u huB) (norm_nonneg v))
            _ = (1 / 27 : ℝ) * ‖v‖ := by ring
        linarith [norm_sub_norm_le v (fderiv ℝ F u v), norm_sub_rev v (fderiv ℝ F u v)]
      have hF_at : HasFDerivAt F (fderiv ℝ F u) u :=
        ((hF_smooth.contDiffAt (hB_open.mem_nhds huB)).differentiableAt (by decide)).hasFDerivAt
      have hf_C_fd : fderiv ℝ f_C (b_iso u) =
          (b_iso.toContinuousLinearMap.comp (fderiv ℝ F u)).comp
            b_iso.symm.toContinuousLinearMap := by
        have h1 : HasFDerivAt (F ∘ b_iso.symm)
            ((fderiv ℝ F u).comp b_iso.symm.toContinuousLinearMap) (b_iso u) := by
          have ha : HasFDerivAt F (fderiv ℝ F u) (b_iso.symm (b_iso u)) := by
            simpa using hF_at
          exact ha.comp (b_iso u) b_iso.symm.toContinuousLinearMap.hasFDerivAt
        exact (b_iso.toContinuousLinearMap.hasFDerivAt.comp (b_iso u) h1).fderiv
      have hf_C_lb : ∀ v : ℂ, (26 / 27 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ f_C (b_iso u) v‖ := by
        intro v
        rw [hf_C_fd]
        change (26 / 27 : ℝ) * ‖v‖ ≤ ‖b_iso (fderiv ℝ F u (b_iso.symm v))‖
        rw [b_iso.norm_map]
        simpa [b_iso.symm.norm_map] using hF_lb (b_iso.symm v)
      have hnd := le_normDet_of_lower_bound Complex.finrank_real_complex (fderiv ℝ f_C (b_iso u))
        (by norm_num : (0 : ℝ) < 26 / 27) hf_C_lb
      rw [LinearMap.normDet_eq_abs_det] at hnd
      exact (by norm_num : (3 / 4 : ℝ) ≤ (26 / 27 : ℝ) ^ 2).trans hnd
    have hrhs : (∫⁻ y : ℂ, (ENat.card ↥{z ∈ S_C | f_C z = y} : ℝ≥0∞) * w_ind y) ≤
        volume H_C := by
      have hle_ind : ∀ y : ℂ, (ENat.card ↥{z ∈ S_C | f_C z = y} : ℝ≥0∞) * w_ind y ≤ w_ind y := by
        intro y
        have hsubsing : Subsingleton ↥{z ∈ S_C | f_C z = y} := by
          refine ⟨fun a b ↦ Subtype.ext ?_⟩
          obtain ⟨u₁, hu₁, ha⟩ := a.property.1
          obtain ⟨u₂, hu₂, hb⟩ := b.property.1
          have heqF : F u₁ = F u₂ := by
            have := a.property.2.trans b.property.2.symm
            rw [← ha, ← hb] at this
            simpa [f_C] using this
          rw [← ha, ← hb, hF_inj hu₁.1 hu₂.1 heqF]
        have hcard_le : (ENat.card ↥{z ∈ S_C | f_C z = y} : ℝ≥0∞) ≤ 1 := by
          have : ENat.card ↥{z ∈ S_C | f_C z = y} ≤ 1 := by
            rw [ENat.card_le_one_iff_subsingleton]; exact hsubsing
          exact_mod_cast this
        calc (ENat.card ↥{z ∈ S_C | f_C z = y} : ℝ≥0∞) * w_ind y
            ≤ 1 * w_ind y := mul_le_mul_left hcard_le _
          _ = w_ind y := one_mul _
      exact (lintegral_mono hle_ind).trans_eq (by
        simp [w_ind, lintegral_indicator hH_C_meas])
    have hcontra : ENNReal.ofReal ((3 / 4 : ℝ) * (2499 / 10000 : ℝ) * Real.pi * R' ^ 2) ≤
        ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) := by
      calc ENNReal.ofReal ((3 / 4 : ℝ) * (2499 / 10000 : ℝ) * Real.pi * R' ^ 2)
          = ENNReal.ofReal (3 / 4 : ℝ) * ENNReal.ofReal ((2499 / 10000 : ℝ) * Real.pi * R' ^ 2) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
        _ ≤ ENNReal.ofReal (3 / 4 : ℝ) * volume S_C := mul_le_mul_right hA_mid_vol _
        _ ≤ volume H_C := hlhs.trans (hEq_ind.le.trans hrhs)
        _ ≤ ENNReal.ofReal (Real.pi * (R' / 100) ^ 2) := hvol_holes
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcontra
    nlinarith [Real.pi_pos, sq_pos_of_pos hR']
  -- Step D: Show `mfderiv IP IP (r_ret ∘ Sk.position) z` is injective on `U_low`,
  -- deduce `h_k` is a proper finite covering over `B_both` with constant fiber card `m_h ≥ 1`.
  have hmf_inj : ∀ z ∈ U_low, Injective (mfderiv IP IP (r_ret ∘ Sk.position) z) := by
    intro z hz v₁ v₂ hv
    have hsub : mfderiv IP IP (r_ret ∘ Sk.position) z (v₁ - v₂) = 0 := by
      rw [map_sub, hv, sub_self]
    let v : Plane := v₁ - v₂
    suffices v = 0 by exact sub_eq_zero.mp this
    have hz_t : Sk.position z ∈ t_ret := hCl_sub_t (subset_closure hz)
    have hρ_md : MDifferentiableAt IP IP (r_ret ∘ Sk.position) z :=
      ((hr_ret_smooth.contMDiffAt (ht_ret_open.mem_nhds hz_t)).comp z
        hSmooth.contMDiffAt).mdifferentiableAt (by decide)
    have hι_md : MDifferentiableAt IP 𝓘(ℝ, E) D.atlas.immersion (r_ret (Sk.position z)) :=
      D.atlas.contMDiff_immersion.contMDiffAt.mdifferentiableAt (by decide)
    have hq_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) q_ret (Sk.position z) :=
      (hq_smooth.contDiffAt (ht_ret_open.mem_nhds hz_t)).contMDiffAt.mdifferentiableAt (by decide)
    have hp_md : MDifferentiableAt IP 𝓘(ℝ, E) Sk.position z :=
      hSmooth.contMDiffAt.mdifferentiableAt (by decide)
    have h0_comp : mfderiv IP 𝓘(ℝ, E) (q_ret ∘ Sk.position) z v = 0 := by
      have h1 : mfderiv IP 𝓘(ℝ, E) (D.atlas.immersion ∘ (r_ret ∘ Sk.position)) z =
          (mfderiv IP 𝓘(ℝ, E) D.atlas.immersion (r_ret (Sk.position z))).comp
            (mfderiv IP IP (r_ret ∘ Sk.position) z) :=
        mfderiv_comp z hι_md hρ_md
      change mfderiv IP 𝓘(ℝ, E) (D.atlas.immersion ∘ (r_ret ∘ Sk.position)) z v = 0
      rw [h1, ContinuousLinearMap.comp_apply, hsub, map_zero]
    have hR_zero : fderiv ℝ q_ret (Sk.position z) (mfderiv IP 𝓘(ℝ, E) Sk.position z v) = 0 := by
      have h1 := mfderiv_comp z hq_md hp_md
      rw [h1, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at h0_comp
      exact h0_comp
    obtain ⟨idx, hidx⟩ := Sk.cover z
    let cM := Sk.charts idx
    have hc_md : MDifferentiableAt IP IP cM.symm (cM z) :=
      ((Sk.chartSmooth idx).contMDiffAt (cM.open_target.mem_nhds (cM.map_source hidx))).mdifferentiableAt
        (by decide)
    have hcomp_c : ∀ a : TangentSpace IP (cM z),
        fderiv ℝ (Sk.position ∘ cM.symm) (cM z) a =
          mfderiv IP 𝓘(ℝ, E) Sk.position (cM.symm (cM z))
            (mfderiv IP IP cM.symm (cM z) a) := by
      intro a
      have hp_at : MDifferentiableAt IP 𝓘(ℝ, E) Sk.position (cM.symm (cM z)) :=
        hSmooth.contMDiffAt.mdifferentiableAt (by decide)
      have h1 := mfderiv_comp (cM z) hp_at hc_md
      rw [mfderiv_eq_fderiv] at h1
      exact DFunLike.congr_fun h1 a
    have hev_F : Sk.position ∘ cM.symm =ᶠ[𝓝 (cM z)] Sk.position ∘ Sk.inverse idx := by
      filter_upwards [cM.open_target.mem_nhds (cM.map_source hidx)] with x hx
      change Sk.position (cM.symm x) = Sk.position (Sk.inverse idx x)
      rw [Sk.inverse_eq idx hx]
    have hF_inj : Injective (fderiv ℝ (Sk.position ∘ cM.symm) (cM z)) := by
      rw [hev_F.fderiv_eq]; exact Sk.injective_position_fderiv idx (cM.map_source hidx)
    have hc_inj : Injective (mfderiv IP IP cM.symm (cM z)) := by
      intro a b hab
      apply hF_inj
      rw [hcomp_c a, hcomp_c b, hab]
    have hc_surj : Surjective (mfderiv IP IP cM.symm (cM z)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hc_inj
    have hleft_z : cM.symm (cM z) = z := cM.left_inv hidx
    let v' : TangentSpace IP (cM.symm (cM z)) := hleft_z.symm ▸ v
    obtain ⟨w, hw⟩ := hc_surj v'
    let u : E := mfderiv IP 𝓘(ℝ, E) Sk.position z v
    have htrans_mf : ∀ {z₁ z₂ : M} (hz : z₁ = z₂) (v₂ : TangentSpace IP z₂),
        mfderiv IP 𝓘(ℝ, E) Sk.position z₁ (hz.symm ▸ v₂) =
          mfderiv IP 𝓘(ℝ, E) Sk.position z₂ v₂ := by
      intro z₁ z₂ hz v₂; subst hz; rfl
    have hu_eq : u = fderiv ℝ (Sk.position ∘ Sk.inverse idx) (cM z) w := by
      rw [← hev_F.fderiv_eq, hcomp_c w, hw]
      exact (htrans_mf hleft_z v).symm
    have hu_T : (Sk.tangentPlane z).val u = u := by
      rw [Sk.tangentPlane_val_eq_chart_range_starProjection hidx]
      exact Submodule.starProjection_eq_self_iff.mpr ⟨w, hu_eq.symm⟩
    have herr_t := htilt_err z hz u
    rw [hu_T] at herr_t
    have herr_r := ((fderiv ℝ q_ret (Sk.position z) - P₀.starProjection).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hRet_deriv z hz) (norm_nonneg u))
    rw [sub_apply, hR_zero, zero_sub, norm_neg] at herr_r
    have hu_zero : u = 0 := norm_eq_zero.mp (by
      linarith [norm_nonneg u, norm_sub_norm_le u (P₀.starProjection u)])
    have hw_zero : (w : Plane) = 0 := by
      apply Sk.injective_position_fderiv idx (cM.map_source hidx)
      rw [← hu_eq, hu_zero]; exact (map_zero _).symm
    have hv'_zero : v' = 0 := by
      rw [← hw, show w = (0 : TangentSpace IP (cM z)) from hw_zero, map_zero]
    have htrans_zero : ∀ {z₁ z₂ : M} (hz : z₁ = z₂) (v₂ : TangentSpace IP z₂),
        (hz.symm ▸ v₂ : TangentSpace IP z₁) = 0 → v₂ = 0 := by
      intro z₁ z₂ hz v₂ h; subst hz; exact h
    exact htrans_zero hleft_z v hv'_zero
  have hloc_h : ∀ z ∈ U_low, ∃ e_h : OpenPartialHomeomorph M P₀,
      z ∈ e_h.source ∧ e_h.source ⊆ Sk.position ⁻¹' t_ret ∧ EqOn e_h h_k e_h.source := by
    intro z hz
    obtain ⟨e_loc, hy_src, he_z, he_tgt, he_right, _⟩ :=
      exists_smooth_normalRetraction_local_inverse D.atlas hSmooth ht_ret_open hr_ret_smooth
        (hCl_sub_t (subset_closure hz)) (hmf_inj z hz)
    let e_loc' := e_loc.restrOpen (e_loc.source ∩ e_φ₀.source)
      (e_loc.open_source.inter e_φ₀.open_source)
    have hy_src' : r_ret (Sk.position z) ∈ e_loc'.source :=
      ⟨hy_src, ⟨hy_src, hr_in_e z hz⟩⟩
    have hz_loc' : z ∈ e_loc'.target := by
      have := e_loc'.map_source hy_src'
      change e_loc (r_ret (Sk.position z)) ∈ e_loc'.target at this
      rwa [he_z] at this
    have hsymm_z : e_loc'.symm z = r_ret (Sk.position z) := by
      have h := e_loc'.left_inv hy_src'
      change e_loc'.symm (e_loc (r_ret (Sk.position z))) = r_ret (Sk.position z) at h
      rwa [he_z] at h
    let e_h := e_loc'.symm.trans e_φ₀
    refine ⟨e_h, ⟨hz_loc', ?_⟩, ?_, ?_⟩
    · change e_loc'.symm z ∈ e_φ₀.source
      rw [hsymm_z]; exact hr_in_e z hz
    · intro x hx
      have heq_x : e_loc (e_loc'.symm x) = x := e_loc'.right_inv hx.1
      rw [← heq_x]
      exact he_tgt (e_loc.map_source (e_loc'.map_target hx.1).1)
    · intro x hx
      have hy_in : e_loc'.symm x ∈ e_loc'.source := e_loc'.map_target hx.1
      have heq_r : e_loc'.symm x = r_ret (Sk.position x) := by
        have h1 := he_right (e_loc'.symm x) hy_in.1
        have h2 : e_loc (e_loc'.symm x) = x := e_loc'.right_inv hx.1
        rw [h2] at h1; exact h1.symm
      change e_φ₀ (e_loc'.symm x) = π₀ (D.atlas.immersion (r_ret (Sk.position x)))
      rw [he_eq (show e_loc'.symm x ∈ e_φ₀.source from hx.2), heq_r]; rfl
  -- Apply `proper_and_finite_covering_of_open_patch_avoids_frontier` on the open subtype `T_sub`.
  let T_sub : Set M := Sk.position ⁻¹' t_ret
  have hT_open : IsOpen T_sub := ht_ret_open.preimage hSmooth.continuous
  let U_sub : Set T_sub := Subtype.val ⁻¹' U_low
  let h_sub : T_sub → P₀ := h_k ∘ Subtype.val
  have hh_sub_cont : Continuous h_sub := by
    refine π₀.continuous.comp ((hq_smooth.continuousOn.comp_continuous
      (hSmooth.continuous.comp continuous_subtype_val) (fun x ↦ x.2)))
  have hU_sub_open : IsOpen U_sub := hU_low_open.preimage continuous_subtype_val
  have hcl_sub_eq : Subtype.val '' closure U_sub = closure U_low := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_closure_iff.mpr fun O hO hxO ↦ by
        obtain ⟨y, hyO, hyU⟩ := mem_closure_iff.mp hx (Subtype.val ⁻¹' O)
          (hO.preimage continuous_subtype_val) hxO
        exact ⟨y.val, hyO, hyU⟩
    · intro x hx
      refine ⟨⟨x, hCl_sub_t hx⟩, ?_, rfl⟩
      refine mem_closure_iff.mpr fun O hO hxO ↦ ?_
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
      obtain ⟨y, hyO', hyU⟩ := mem_closure_iff.mp hx O' hO' hxO
      exact ⟨⟨y, hCl_sub_t (subset_closure hyU)⟩, hyO', hyU⟩
  have hcl_sub_comp : IsCompact (closure U_sub) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, hcl_sub_eq]
    exact hCl_comp
  have hfr_sub_sub : Subtype.val '' frontier U_sub ⊆ frontier U_low := by
    rintro _ ⟨x, ⟨hxcl, hxni⟩, rfl⟩
    refine ⟨hcl_sub_eq ▸ ⟨x, hxcl, rfl⟩, fun hxi ↦ hxni ?_⟩
    rw [hU_sub_open.interior_eq]
    rw [hU_low_open.interior_eq] at hxi
    exact hxi
  have hAvoid_sub : Disjoint (h_sub '' frontier U_sub) B_both := by
    refine Set.disjoint_left.mpr fun y ⟨x, hx, hxy⟩ hyB ↦ ?_
    exact Set.disjoint_left.mp hDisj_fr_h ⟨x.val, hfr_sub_sub ⟨x, hx, rfl⟩, hxy⟩ hyB
  have hLocal_sub : IsLocalHomeomorphOn h_sub U_sub := by
    refine fun x hx ↦ ?_
    obtain ⟨e_h, hxe, he_sub, he_eq⟩ := hloc_h x.val hx
    let inv_sub : P₀ → T_sub := fun w ↦
      if hw : w ∈ e_h.target then ⟨e_h.symm w, he_sub (e_h.map_target hw)⟩ else x
    let e_sub : OpenPartialHomeomorph T_sub P₀ :=
      { toFun := h_sub
        invFun := inv_sub
        source := Subtype.val ⁻¹' e_h.source
        target := e_h.target
        map_source' := fun z hz ↦ by
          change h_k z.val ∈ e_h.target
          rw [← he_eq hz]; exact e_h.map_source hz
        map_target' := fun w hw ↦ by
          dsimp only [inv_sub]; rw [dite_eq_left hw]; exact e_h.map_target hw
        left_inv' := fun z hz ↦ by
          have hmz : h_k z.val ∈ e_h.target := by rw [← he_eq hz]; exact e_h.map_source hz
          dsimp only [inv_sub, h_sub, Function.comp_apply]
          rw [dite_eq_left hmz]
          exact Subtype.ext (by dsimp only; rw [← he_eq hz]; exact e_h.left_inv hz)
        right_inv' := fun w hw ↦ by
          dsimp only [inv_sub, h_sub, Function.comp_apply]
          rw [dite_eq_left hw]
          rw [← he_eq (e_h.map_target hw)]; exact e_h.right_inv hw
        open_source := e_h.open_source.preimage continuous_subtype_val
        open_target := e_h.open_target
        continuousOn_toFun := hh_sub_cont.continuousOn
        continuousOn_invFun := by
          refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
          have heq : Subtype.val ∘ e_h.target.domRestrict inv_sub =
              e_h.target.domRestrict e_h.symm := funext fun w ↦ by
            dsimp only [Function.comp_apply, Set.domRestrict_apply, inv_sub]
            rw [dite_eq_left w.2]
          rw [heq]
          exact continuousOn_iff_continuous_domRestrict.mp e_h.continuousOn_symm }
    refine ⟨e_sub, hxe, rfl⟩
  obtain ⟨_, hCov_sub, hFin_sub⟩ := proper_and_finite_covering_of_open_patch_avoids_frontier
    hh_sub_cont hU_sub_open hcl_sub_comp hB_open hAvoid_sub hLocal_sub
  let e_U : ↥U_sub ≃ₜ ↥U_low :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, hCl_sub_t (subset_closure x.property)⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hcont_dom_h : Continuous (U_low.domRestrict h_k) :=
    hh_sub_cont.comp (continuous_subtype_val.comp e_U.symm.continuous)
  have hCov_h : IsCoveringMapOn (U_low.domRestrict h_k) B_both :=
    IsCoveringMapOn.of_isCoveringMap_restrictPreimage B_both hB_open
      (hB_open.preimage hcont_dom_h)
      (hCov_sub.isCoveringMap_restrictPreimage.comp_homeomorph
        { toFun := fun x ↦ ⟨e_U.symm x.1, x.2⟩
          invFun := fun x ↦ ⟨e_U x.1, x.2⟩
          left_inv := fun x ↦ Subtype.ext (e_U.apply_symm_apply x.1)
          right_inv := fun x ↦ Subtype.ext (e_U.symm_apply_apply x.1)
          continuous_toFun := (e_U.symm.continuous.comp continuous_subtype_val).subtype_mk (fun x ↦ x.2)
          continuous_invFun := (e_U.continuous.comp continuous_subtype_val).subtype_mk (fun x ↦ x.2) })
  have hFin_h : ∀ y ∈ B_both, ((U_low.domRestrict h_k) ⁻¹' {y}).Finite := by
    intro y hy
    let _ : Finite ↥((U_sub.domRestrict h_sub) ⁻¹' {y}) := hFin_sub y hy
    have heqv : ↥((U_low.domRestrict h_k) ⁻¹' {y}) ≃ ↥((U_sub.domRestrict h_sub) ⁻¹' {y}) :=
      { toFun := fun x ↦ ⟨e_U.symm x.val, x.property⟩
        invFun := fun x ↦ ⟨e_U x.val, x.property⟩
        left_inv := fun x ↦ Subtype.ext (e_U.apply_symm_apply x.val)
        right_inv := fun x ↦ Subtype.ext (e_U.symm_apply_apply x.val) }
    let _ : Finite ↥((U_low.domRestrict h_k) ⁻¹' {y}) := Finite.of_equiv _ heqv.symm
    exact Set.toFinite _
  obtain ⟨m_h, hCount_h, hPos_h, _⟩ :=
    exists_const_card_open_patch_fiber_of_covering hCov_h hFin_h Subset.rfl hB_conn ⟨w_def, hw_def⟩
  have hm_h_pos : 0 < m_h := hPos_h.mpr hF_hit
  -- Step E: Prove `m_h = 1` by comparing the retracted Jacobian upper bound with `hArea_emb`.
  have hm_h_eq_one : m_h = 1 := by
    let U_h : Set M := U_low ∩ h_k ⁻¹' B_both
    have hU_h_open : IsOpen U_h := by
      have hsub_open : IsOpen (U_sub ∩ h_sub ⁻¹' B_both) :=
        hU_sub_open.inter (hB_open.preimage hh_sub_cont)
      have heq_img : Subtype.val '' (U_sub ∩ h_sub ⁻¹' B_both) = U_h := by
        ext x; constructor
        · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩; exact ⟨hz1, hz2⟩
        · rintro ⟨hx1, hx2⟩; exact ⟨⟨x, hCl_sub_t (subset_closure hx1)⟩, ⟨hx1, hx2⟩, rfl⟩
      rw [← heq_img]
      exact hT_open.isOpenMap_subtype_val _ hsub_open
    let p_h : M → ℂ := fun x ↦ b_iso (π₀ (q_ret (Sk.position x)))
    have hB_C_meas : MeasurableSet (b_iso '' B_both) :=
      (b_iso.toHomeomorph.isOpenMap B_both hB_open).measurableSet
    have hlo : (m_h : ℝ≥0∞) * volume (b_iso '' B_both) ≤
        ∫⁻ y : ℂ, (ENat.card ↥{x ∈ U_h | p_h x = y} : ℝ≥0∞) := by
      rw [← setLIntegral_const]
      refine (setLIntegral_congr_fun hB_C_meas fun y hy ↦ ?_).trans_le (setLIntegral_le_lintegral _ _)
      obtain ⟨w, hwB, rfl⟩ := hy
      obtain ⟨hFin_w, hcard_w⟩ := hCount_h w hwB
      let _ : Finite ↥(U_low ∩ h_k ⁻¹' {w}) := hFin_w
      have heqv : ↥{x ∈ U_h | p_h x = b_iso w} ≃ ↥(U_low ∩ h_k ⁻¹' {w}) :=
        { toFun := fun x ↦ ⟨x.val, x.property.1.1, b_iso.injective x.property.2⟩
          invFun := fun x ↦ ⟨x.val, ⟨x.property.1, show h_k x.val ∈ B_both from
            (show h_k x.val = w from x.property.2).symm ▸ hwB⟩, congrArg b_iso x.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [ENat.card_congr heqv, ENat.card_eq_coe_natCard, ENat.toENNReal_coe, hcard_w]
    have hup := lintegral_retracted_fiber_card_le Sk hSmooth P₀ b_iso ht_ret_open hq_smooth
      hU_h_open (inter_subset_left.trans fun _ hx ↦ hCl_sub_t (subset_closure hx))
      (fun x hx ↦ hRet_deriv x hx.1)
    have harea_ub : Sk.area U_h <
        ENNReal.ofReal (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * R') ^ 2) := by
      have hsub : U_h ⊆ D.compSet i₀ k ∩ Sk.position ⁻¹' Metric.ball x₀ ((51 / 50 : ℝ) * R') :=
        fun z hz ↦ ⟨hU_low_comp hz.1, hInBall_h z hz.1 hz.2⟩
      have hfin : Sk.area (D.compSet i₀ k ∩ Sk.position ⁻¹' Metric.ball x₀ ((51 / 50 : ℝ) * R')) ≠ ⊤ := by
        let _ := Sk.area_compact_finite
        exact ((measure_mono (inter_subset_right.trans (preimage_mono Metric.ball_subset_closedBall))).trans_lt
          (Sk.proper.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top).ne
      calc Sk.area U_h
          ≤ Sk.area (D.compSet i₀ k ∩ Sk.position ⁻¹' Metric.ball x₀ ((51 / 50 : ℝ) * R')) :=
            measure_mono hsub
        _ = ENNReal.ofReal (Sk.area.real (D.compSet i₀ k ∩
              Sk.position ⁻¹' Metric.ball x₀ ((51 / 50 : ℝ) * R'))) := by
            rw [measureReal_def, ENNReal.ofReal_toReal hfin]
        _ < ENNReal.ofReal (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * R') ^ 2) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
              (hArea_emb ((51 / 50 : ℝ) * R') ⟨by positivity, le_rfl⟩)
    have hlt_two : (m_h : ℝ≥0∞) * volume (b_iso '' B_both) < 2 * volume (b_iso '' B_both) := by
      calc (m_h : ℝ≥0∞) * volume (b_iso '' B_both)
          ≤ ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) * Sk.area U_h := hlo.trans hup
        _ < ENNReal.ofReal ((33 / 32 : ℝ) ^ 2) *
              ENNReal.ofReal (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * R') ^ 2) :=
            ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
              ENNReal.ofReal_ne_top harea_ub
        _ = ENNReal.ofReal ((33 / 32 : ℝ) ^ 2 * (Real.pi * (1 + 1 / 8) * ((51 / 50 : ℝ) * R') ^ 2)) :=
            (ENNReal.ofReal_mul (by norm_num)).symm
        _ ≤ ENNReal.ofReal (2 * ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2)) := by
            apply ENNReal.ofReal_le_ofReal
            nlinarith [Real.pi_pos, sq_pos_of_pos hR']
        _ = 2 * ENNReal.ofReal ((9999 / 10000 : ℝ) * Real.pi * R' ^ 2) := by
            rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
        _ ≤ 2 * volume (b_iso '' B_both) := mul_le_mul_right hvol_B 2
    have hvol_pos : volume (b_iso '' B_both) ≠ 0 :=
      (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hvol_B).ne'
    have hvol_fin : volume (b_iso '' B_both) ≠ ⊤ := by
      have hsub : b_iso '' B_both ⊆ Metric.ball (b_iso c₀) R' := by
        rintro _ ⟨u, ⟨hu, _⟩, rfl⟩
        simpa [Metric.mem_ball, b_iso.isometry.dist_eq] using hu
      exact ne_top_of_le_ne_top measure_ball_ne_top (measure_mono hsub)
    have hcast_lt : (m_h : ℝ≥0∞) < 2 := (ENNReal.mul_lt_mul_iff_left hvol_pos hvol_fin).mp hlt_two
    have hm_lt : m_h < 2 := by exact_mod_cast hcast_lt
    omega
  -- Step F: Define `Φ_α` inverting `r_ret ∘ Sk.position` on `W_α \ B_set_α`.
  have huniq_r : ∀ y ∈ W_α \ B_set_α, ∃! z : M, z ∈ U_low ∧ r_ret (Sk.position z) = y := by
    intro y hy
    have hw : e_φ₀ y ∈ B_both := hW_sdiff_map y hy
    obtain ⟨hFin_w, hcard_w⟩ := hCount_h (e_φ₀ y) hw
    rw [hm_h_eq_one] at hcard_w
    let _ : Finite ↥(U_low ∩ h_k ⁻¹' {e_φ₀ y}) := hFin_w
    obtain ⟨⟨z, hzU, hzw⟩⟩ := (Nat.card_pos_iff.mp (by rw [hcard_w]; norm_num)).1
    have hrz : r_ret (Sk.position z) = y := by
      apply e_φ₀.injOn (hr_in_e z hzU) hy.1.1
      rw [he_eq (hr_in_e z hzU)]
      exact hzw
    refine ⟨z, ⟨hzU, hrz⟩, fun z' ⟨hz'U, hrz'⟩ ↦ ?_⟩
    have hz'w : h_k z' = e_φ₀ y := by
      change π₀ (D.atlas.immersion (r_ret (Sk.position z'))) = e_φ₀ y
      rw [hrz', he_eq hy.1.1]; rfl
    have hinj := (Nat.card_eq_one_iff_exists.mp hcard_w).choose_spec
    exact congrArg Subtype.val
      ((hinj ⟨z', hz'U, hz'w⟩).trans (hinj ⟨z, hzU, hzw⟩).symm)
  let Φ_α : D.atlas.manifold → M := fun y ↦
    if hy : y ∈ W_α \ B_set_α then (huniq_r y hy).choose else z_def
  have hΦ_mem : ∀ y ∈ W_α \ B_set_α, Φ_α y ∈ U_low := fun y hy ↦ by
    dsimp [Φ_α]; rw [dite_eq_left hy]; exact (huniq_r y hy).choose_spec.1.1
  have hΦ_right : ∀ y ∈ W_α \ B_set_α, r_ret (Sk.position (Φ_α y)) = y := fun y hy ↦ by
    dsimp [Φ_α]; rw [dite_eq_left hy]; exact (huniq_r y hy).choose_spec.1.2
  have hΦ_uniq : ∀ y ∈ W_α \ B_set_α, ∀ z ∈ U_low, r_ret (Sk.position z) = y → Φ_α y = z :=
    fun y hy z hz hrz ↦ by
      dsimp [Φ_α]; rw [dite_eq_left hy]
      exact ((huniq_r y hy).choose_spec.2 z ⟨hz, hrz⟩).symm
  have hV_open : IsOpen (W_α \ B_set_α) := hW_open.sdiff hB_set_closed
  have hΦ_loc : ∀ y ∈ W_α \ B_set_α, ∃ e_y : OpenPartialHomeomorph D.atlas.manifold M,
      y ∈ e_y.source ∧ e_y.source ⊆ W_α \ B_set_α ∧
      EqOn e_y Φ_α e_y.source ∧ ContMDiffOn IP IP ∞ e_y e_y.source := by
    intro y hy
    let z := Φ_α y
    have hzU : z ∈ U_low := hΦ_mem y hy
    have hrz : r_ret (Sk.position z) = y := hΦ_right y hy
    obtain ⟨e₀, hy_src, he₀_y, _, he₀_right, he₀_smooth⟩ :=
      exists_smooth_normalRetraction_local_inverse D.atlas hSmooth ht_ret_open hr_ret_smooth
        (hCl_sub_t (subset_closure hzU)) (hmf_inj z hzU)
    rw [hrz] at hy_src he₀_y
    let O_y : Set D.atlas.manifold := (W_α \ B_set_α) ∩ (e₀.source ∩ e₀ ⁻¹' U_low)
    have hO_open : IsOpen O_y :=
      hV_open.inter (e₀.continuousOn.isOpen_inter_preimage e₀.open_source hU_low_open)
    let e_y : OpenPartialHomeomorph D.atlas.manifold M := e₀.restrOpen O_y hO_open
    refine ⟨e_y, ⟨hy_src, hy, hy_src, by change e₀ y ∈ U_low; rwa [he₀_y]⟩, ?_, ?_, ?_⟩
    · intro w hw; exact hw.2.1
    · intro w hw
      have hw_r : r_ret (Sk.position (e₀ w)) = w := he₀_right w hw.1
      have hw_U : e₀ w ∈ U_low := hw.2.2.2
      exact (hΦ_uniq w hw.2.1 (e₀ w) hw_U hw_r).symm
    · exact he₀_smooth.mono fun _ hw ↦ hw.1
  have hΦ_smooth : ContMDiffOn IP IP ∞ Φ_α (W_α \ B_set_α) := by
    intro y hy
    obtain ⟨e_y, hy_src, _, he_eq, he_smooth⟩ := hΦ_loc y hy
    have hev : Φ_α =ᶠ[𝓝 y] e_y := by
      filter_upwards [e_y.open_source.mem_nhds hy_src] with w hw
      exact (he_eq hw).symm
    exact ((he_smooth.contMDiffAt (e_y.open_source.mem_nhds hy_src)).congr_of_eventuallyEq
      hev).contMDiffWithinAt
  exact ⟨Φ_α, hW_open, hB_set_closed, hB_set_sub_W,
    fun y hy ↦ ⟨hΦ_mem y hy, hU_low_comp (hΦ_mem y hy), hΦ_right y hy⟩,
    hΦ_smooth, injOn_of_normalRetraction_rightInv hΦ_right, hΦ_loc⟩

end DegreeOneNormalLift

end LeanGeometry.Ilmanen1995
