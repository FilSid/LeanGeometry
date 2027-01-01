module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Linarith

/-! # Literal image of a replacement disk (Ilmanen 1995, p. 24)

An omitted value would give a continuous square root on the entire plane after extending
by the identity. On a sufficiently large double circuit the root must choose a constant
sign, impossible at antipodes. The projection need not take values in the original disk.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set

private theorem no_even_square_root_on_circle {q : ℂ → ℂ} (hc : Continuous q)
    (he : ∀ z, q (-z) = q z) {R : ℝ} (hR : 0 < R)
    (hq : ∀ z ∈ sphere (0 : ℂ) R, q z ^ 2 = z ^ 2) : False := by
  have hconn := isPreconnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)
    0 R
  have hcover : sphere (0 : ℂ) R ⊆ {z | q z = z} ∪ {z | q z = -z} :=
    fun z hz ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (hq z hz)
  have hpos : (R : ℂ) ∈ sphere (0 : ℂ) R := by simp [hR.le]
  have hneg : -(R : ℂ) ∈ sphere (0 : ℂ) R := by simp [hR.le]
  have hmeet : (sphere (0 : ℂ) R ∩ {z | q z = z}).Nonempty ∧
      (sphere (0 : ℂ) R ∩ {z | q z = -z}).Nonempty := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hq _ hpos) with h | h
    · exact ⟨⟨_, hpos, h⟩, ⟨_, hneg, by change q _ = - -_; rw [he, h, neg_neg]⟩⟩
    · exact ⟨⟨_, hneg, (he _).trans h⟩, ⟨_, hpos, h⟩⟩
  obtain ⟨z, hz, ha, hb⟩ := isPreconnected_closed_iff.mp hconn _ _
    (isClosed_eq hc continuous_id) (isClosed_eq hc continuous_id.neg) hcover hmeet.1 hmeet.2
  have hzero : z = 0 := CharZero.neg_eq_self_iff.mp (hb.symm.trans ha)
  exact hR.ne (by simpa [hzero] using hz)

/-- Fixing the boundary forces every interior value, even if the disk is not preserved. -/
public theorem ball_subset_image_of_fixed_circle
    {r : ℝ} (hr : 0 < r) {p : ℂ → ℂ}
    (hp : ContinuousOn p (closedBall 0 r)) (hb : ∀ z, ‖z‖ = r → p z = z) :
    ball 0 r ⊆ p '' ball 0 r := by
  classical
  let f := (ball (0 : ℂ) r).piecewise p id
  have hf : Continuous f := by
    refine continuous_piecewise ?_ (hp.mono closure_ball_subset_closedBall) continuousOn_id
    intro z hz
    exact hb z (by simpa using frontier_ball_subset_sphere hz)
  intro y hy
  by_contra hmiss
  have hne : 0 ∉ (fun z ↦ f z - y) '' univ := by
    rintro ⟨z, _, he⟩
    have h : f z = y := sub_eq_zero.mp he
    by_cases hz : z ∈ ball (0 : ℂ) r
    · exact hmiss ⟨z, hz, by simpa [f, hz] using h⟩
    · have : z = y := by simpa [f, hz] using h
      exact hz (this.symm ▸ hy)
  have hsc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  obtain ⟨g, hg, hg₂⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_univ
    (hf.sub continuous_const).continuousOn hne (n := 2) (by decide)
  have hgc := continuousOn_univ.mp hg
  let R := r + ‖y‖ + 1
  refine no_even_square_root_on_circle (q := fun z ↦ g (y + z ^ 2))
    (hgc.comp (continuous_const.add (continuous_id.pow 2))) (by simp) (R := R)
    (by unfold R; positivity) ?_
  intro z hz
  have hz' : ‖z‖ = R := by simpa using hz
  have hout : y + z ^ 2 ∉ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, not_lt]
    have h := norm_sub_le (y + z ^ 2) y
    rw [add_sub_cancel_left, norm_pow, hz'] at h
    unfold R at h
    nlinarith [norm_nonneg y, sq_nonneg (r + ‖y‖)]
  rw [hg₂]
  simp [f, hout]

namespace CollaredRegion

variable {Y : Type*} [TopologicalSpace Y] {a R : ℝ} {p : ℂ → Y}
    (e : OpenPartialHomeomorph Y ℂ)

/-- The image test for an open chart disk. Only the projection on the collar is
prescribed. There is no injectivity requirement, even on the core. -/
public theorem disk_image_eq_iff_mapsTo (ht : e.target = ball 0 R) (ha : a < R)
    (hp : ContinuousOn p (ball 0 R))
    (hfix : ∀ z ∈ ball (0 : ℂ) R, a < ‖z‖ → p z = e.symm z) :
    p '' ball 0 R = e.source ↔ MapsTo p (ball 0 R) e.source := by
  constructor
  · intro him z hz
    rw [← him]
    exact mem_image_of_mem _ hz
  intro hm
  apply Subset.antisymm hm.image_subset
  intro y hy
  have hyR := e.map_source hy
  rw [ht, mem_ball, dist_zero_right] at hyR
  obtain ⟨r, hlow, hhigh⟩ := exists_between (max_lt ha hyR)
  obtain ⟨har, hyr⟩ := max_lt_iff.mp hlow
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hhigh
  have hcont : ContinuousOn (e ∘ p) (closedBall 0 r) :=
    (e.continuousOn.comp hp hm).mono hsub
  have hbd (z : ℂ) (hz : ‖z‖ = r) : (e ∘ p) z = z := by
    have hzR : z ∈ ball (0 : ℂ) R := by rwa [mem_ball, dist_zero_right, hz]
    rw [comp_apply, hfix z hzR (har.trans_eq hz.symm), e.right_inv (ht.symm ▸ hzR)]
  have hym : e y ∈ ball (0 : ℂ) r := by rwa [mem_ball, dist_zero_right]
  obtain ⟨z, hz, he⟩ := ball_subset_image_of_fixed_circle
    ((norm_nonneg _).trans_lt hyr) hcont hbd hym
  have hzR := hsub (ball_subset_closedBall hz)
  exact ⟨z, hzR, e.injOn (hm hzR) hy he⟩

variable [T2Space Y]

/-- Sharp test independent of any ambient extension of the chart: either the raw
image is exactly the prescribed disk, or a point escapes and **every** intermediate
collar circle has a point hit also by the core. The second branch has no continuous
injective parametrization of the same image relative to the collar. -/
public theorem projected_disk_image_dichotomy (ht : e.target = ball 0 R)
    (ha : 0 ≤ a) (haR : a < R) (hp : ContinuousOn p (ball 0 R))
    (hfix : ∀ z ∈ ball (0 : ℂ) R, a < ‖z‖ → p z = e.symm z) :
    p '' ball 0 R = e.source ∨
      (∃ z ∈ closedBall (0 : ℂ) a, p z ∉ e.source) ∧
      (∀ b ∈ Ioo a R, ∃ z ∈ closedBall (0 : ℂ) a, ∃ w ∈ sphere (0 : ℂ) b,
        p z = e.symm w) ∧
      ¬ ∃ q : ℂ → Y, ContinuousOn q (ball 0 R) ∧ InjOn q (ball 0 R) ∧
        (∀ z ∈ ball (0 : ℂ) R, a < ‖z‖ → q z = e.symm z) ∧
        q '' ball 0 R = p '' ball 0 R := by
  by_cases h : MapsTo p (ball 0 R) e.source
  · exact Or.inl ((disk_image_eq_iff_mapsTo e ht haR hp hfix).mpr h)
  right
  have hex : ∃ z ∈ ball (0 : ℂ) R, p z ∉ e.source := by
    by_contra! hn
    exact h (fun z hz ↦ hn z hz)
  obtain ⟨x, hx, hesc⟩ := hex
  have hh : x ∈ closedBall (0 : ℂ) a := by
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hl ↦ hesc ((hfix _ hx hl).symm ▸ e.map_target (ht.symm ▸ hx))
  have hcross (q : ℂ → Y) (hc : ContinuousOn q (ball 0 R))
      (hf : ∀ z ∈ ball (0 : ℂ) R, a < ‖z‖ → q z = e.symm z)
      (him : q '' ball 0 R = p '' ball 0 R) (b : ℝ) (hb : b ∈ Ioo a R) :
      ∃ z ∈ closedBall (0 : ℂ) a, ∃ w ∈ sphere (0 : ℂ) b, q z = e.symm w := by
    let K := e.symm '' closedBall (0 : ℂ) b
    let O := e.source ∩ e ⁻¹' ball 0 b
    have hsub : closedBall (0 : ℂ) b ⊆ e.target := by
      rw [ht]; exact closedBall_subset_ball hb.2
    have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono hsub)).isClosed
    have hO : IsOpen O := e.isOpen_inter_preimage isOpen_ball
    have hoK : O ⊆ K := fun y hy ↦ ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
    have hxK : p x ∉ K := fun hx' ↦ hesc
      ((image_mono hsub).trans e.symm.mapsTo.image_subset hx')
    obtain ⟨c, hac, hcb⟩ := exists_between hb.1
    have hcn : ‖(c : ℂ)‖ = c := by simp [ha.trans hac.le]
    have hct : (c : ℂ) ∈ e.target := by
      rw [ht, mem_ball, dist_zero_right, hcn]; exact hcb.trans hb.2
    have hco : e.symm (c : ℂ) ∈ O := by
      refine ⟨e.map_target hct, ?_⟩
      rw [mem_preimage, e.right_inv hct, mem_ball, dist_zero_right, hcn]; exact hcb
    have hcR : closedBall (0 : ℂ) c ⊆ ball 0 R := closedBall_subset_ball (hcb.trans hb.2)
    have hcc : (c : ℂ) ∈ closedBall (0 : ℂ) c := by
      rw [mem_closedBall, dist_zero_right, hcn]
    have hmeet : (q '' closedBall 0 c ∩ O).Nonempty :=
      ⟨_, ⟨c, hcc, hf _ (hcR hcc) (hac.trans_eq hcn.symm)⟩, hco⟩
    have hconn := isPreconnected_closedBall.image q (hc.mono hcR)
    have hit : ∃ y ∈ q '' closedBall 0 c, y ∈ K ∧ y ∉ O := by
      by_contra! hn
      have hcov : q '' closedBall 0 c ⊆ O ∪ Kᶜ := by
        intro y hy
        by_cases hyK : y ∈ K
        · exact Or.inl (hn y hy hyK)
        · exact Or.inr hyK
      have hpx : p x ∈ q '' ball 0 R := by rw [him]; exact mem_image_of_mem _ hx
      obtain ⟨v, hv, hvx⟩ := hpx
      have hvc : v ∈ closedBall (0 : ℂ) c := by
        rw [mem_closedBall, dist_zero_right]
        apply le_of_not_gt
        intro hv'
        apply hesc
        rw [← hvx, hf _ hv (hac.trans hv')]
        exact e.map_target (ht.symm ▸ hv)
      have hmeet' : (q '' closedBall 0 c ∩ Kᶜ).Nonempty :=
        ⟨p x, ⟨v, hvc, hvx⟩, hxK⟩
      obtain ⟨y, _, hyo, hyk⟩ := hconn O Kᶜ hO hK.isOpen_compl hcov hmeet hmeet'
      exact hyk (hoK hyo)
    obtain ⟨_, ⟨z, hz, rfl⟩, ⟨w, hw, he⟩, hnot⟩ := hit
    have hwt := hsub hw
    have hw' : w ∈ sphere (0 : ℂ) b := by
      refine mem_sphere.mpr (le_antisymm (mem_closedBall.mp hw) (le_of_not_gt ?_))
      intro hlt
      apply hnot
      rw [← he]
      exact ⟨e.map_target hwt, by rwa [mem_preimage, e.right_inv hwt, mem_ball]⟩
    refine ⟨z, ?_, w, hw', he.symm⟩
    rw [mem_closedBall, dist_zero_right]
    apply le_of_not_gt
    intro hgt
    have heq := e.symm.injOn hwt (show z ∈ e.target from ht.symm ▸ hcR hz)
      (he.trans (hf _ (hcR hz) hgt))
    rw [← heq, mem_closedBall, mem_sphere.mp hw'] at hz
    exact hcb.not_ge hz
  refine ⟨⟨x, hh, hesc⟩, hcross p hp hfix rfl, ?_⟩
  rintro ⟨q, hc, hi, hf, him⟩
  obtain ⟨b, hab, hbR⟩ := exists_between haR
  obtain ⟨z, hz, w, hw, he⟩ := hcross q hc hf him b ⟨hab, hbR⟩
  have hw' : ‖w‖ = b := by simpa using hw
  have hwR : w ∈ ball (0 : ℂ) R := by rwa [mem_ball, dist_zero_right, hw']
  have hzw := hi (closedBall_subset_ball haR hz) hwR (he.trans
    (hf _ hwR (hab.trans_eq hw'.symm)).symm)
  rw [mem_closedBall, hzw, dist_zero_right, hw'] at hz
  exact hab.not_ge hz

end CollaredRegion

end LeanGeometry.Ilmanen1995
