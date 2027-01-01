module

public import LeanGeometry.Ilmanen1995.FrameGraphNormalCurvature
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering small slopes from curvature doubling on a prescribed graph

A first exit argument only invokes geometric doubling in the smaller ambient ball
where the graph lies before the first exit. The chart domain uses the product norm.
-/

namespace LeanGeometry.Ilmanen1995
open Filter Function Metric Set Topology
open scoped InnerProductSpace
noncomputable section
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1, 0) : P)
local notation "e₂" => ((0, 1) : P)

private theorem ball_barrier {z : P} {L a b : ℝ} {f : P → ℝ}
    (hf : ContinuousOn f (closedBall z L)) (hz : f z < a) (hb : b < a)
    (h : ∀ r, 0 < r → r ≤ L → (∀ y ∈ ball z r, f y < a) → ∀ y ∈ ball z r, f y ≤ b) :
    ∀ y ∈ closedBall z L, f y < a := by
  intro y hy
  by_contra! hbad
  have hc : IsCompact (closedBall z L ∩ f ⁻¹' Ici a) :=
    (isCompact_closedBall z L).of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
  obtain ⟨x, ⟨hx, hxa⟩, hmin⟩ := hc.exists_isMinOn ⟨y, hy, hbad⟩ (continuous_id.dist
    (continuous_const (y := z))).continuousOn
  change a ≤ f x at hxa
  have hd : 0 < dist x z := dist_pos.mpr (by rintro rfl; exact hz.not_ge hxa)
  have hdL : dist x z ≤ L := mem_closedBall.mp hx
  have hp : ∀ w ∈ ball z (dist x z), f w < a := by
    intro w hw
    by_contra! hn
    exact (mem_ball.mp hw).not_ge (hmin ⟨mem_closedBall.mpr ((mem_ball.mp hw).le.trans hdL), hn⟩)
  have hx' : x ∈ closure (ball z (dist x z)) := by
    rw [closure_ball z hd.ne']
    exact mem_closedBall.mpr le_rfl
  have hxb : f x ≤ b := ContinuousWithinAt.closure_le hx'
    ((hf x hx).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hdL)))
    continuousWithinAt_const (h _ hd hdL hp)
  exact hb.not_ge (hxa.trans hxb)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (e : OrthonormalBasis (Fin 3) ℝ E) {g : P → ℝ} {z : P} {L k : ℝ}

/-- Doubling in an ambient ball suffices to control the Hessian on the whole
parameter ball. This requires no prior slope or graph height bounds. -/
public theorem graph_bounds_of_ambient_curvature_doubling
    (hL : 0 < L) (hcap : L * k ≤ 1/256)
    (hg : ContDiffOn ℝ 2 g (ball z (2 * L))) (hz : D g z = 0)
    (hk : ∀ y ∈ ball z L, dist (frameGraphParam e g y) (frameGraphParam e g z) < 4 * L →
      chartMaxNormalCurvature (frameGraphParam e g) y ≤ 2 * k) :
    ∀ y ∈ ball z L, ‖D g y‖ < quantitativeCGrad ∧
      dist (frameGraphParam e g y) (frameGraphParam e g z) < 4 * L ∧
      ‖D (D g) y‖ ≤ 8 * k := by
  let F := frameGraphParam e g
  let f := fun y ↦ max (L * ‖D g y‖) (dist (F y) (F z) / 8)
  have hsub : closedBall z L ⊆ ball z (2 * L) := closedBall_subset_ball (by linarith)
  have hd := hg.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hF := (contDiffOn_frameGraphParam e hg).continuousOn
  have hf : ContinuousOn f (closedBall z L) :=
    by
      simp only [f, F, dist_eq_norm]
      exact ((continuousOn_const.mul hd.norm).sup ((hF.sub continuousOn_const).norm.div_const 8)).mono hsub
  have hz' : f z < L / 2 := by simp [f, hz, hL]
  have hgood (y : P) (hy : y ∈ ball z L) (h : f y < L / 2) :
      ‖D g y‖ < quantitativeCGrad ∧ dist (F y) (F z) < 4 * L ∧ ‖D (D g) y‖ ≤ 8 * k := by
    obtain ⟨h1, h2⟩ := max_lt_iff.mp h
    have hs : ‖D g y‖ < quantitativeCGrad := by
      apply lt_of_mul_lt_mul_left _ hL.le
      unfold quantitativeCGrad
      linarith
    have hdist : dist (F y) (F z) < 4 * L := by linarith
    refine ⟨hs, hdist, ?_⟩
    have hbound := norm_fderiv_fderiv_le_four_mul_chartMaxNormalCurvature e
      (hg.contDiffAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hy)))) hs.le
    linarith only [hbound, hk y hy hdist]
  have hstep : ∀ r, 0 < r → r ≤ L → (∀ y ∈ ball z r, f y < L / 2) →
      ∀ y ∈ ball z r, f y ≤ L / 4 := by
    intro r hr hrL hpre y hy
    have hball := ball_subset_ball (x := z) hrL
    have hb := hball.trans (ball_subset_closedBall.trans hsub)
    have hgr : ∀ x ∈ ball z r, ‖D g x‖ ≤ quantitativeCGrad := fun x hx ↦
      (hgood x (hball hx) (hpre x hx)).1.le
    have hh : ∀ x ∈ ball z r, ‖D (D g) x‖ ≤ 8 * k := fun x hx ↦
      (hgood x (hball hx) (hpre x hx)).2.2
    have hdiff (x) (hx : x ∈ ball z r) := hg.contDiffAt (isOpen_ball.mem_nhds (hb hx))
    have hm := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hdiff x hx).differentiableAt (by simp)) hgr (mem_ball_self hr) hy
    rw [Real.norm_eq_abs] at hm
    have hm' := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ ((hdiff x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      hh (mem_ball_self hr) hy
    rw [hz, sub_zero] at hm'
    have hdist : ‖y - z‖ < L := by simpa [dist_eq_norm] using (mem_ball.mp (hball hy))
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_left hm' hL.le,
        mul_le_mul_of_nonneg_right hcap (norm_nonneg (y-z)), hdist, hL]
    · unfold F
      rw [dist_eq_norm]
      linarith only [norm_frameGraphParam_sub_le e hm, hdist]
  intro y hy
  exact hgood y hy (ball_barrier hf hz' (by linarith : L / 4 < L / 2) hstep y
    (ball_subset_closedBall hy))

/-- Attaining maximal absolute normal curvature, with the positive sign, forces
the two horizontal axes to diagonalize the second fundamental form. -/
public theorem frameGraphParam_principal_axes
    (hg : ContDiffAt ℝ 2 g z) (hz : D g z = 0)
    (heq : D (D g) z e₁ e₁ = chartMaxNormalCurvature (frameGraphParam e g) z) :
    D (D g) z e₁ e₂ = 0 ∧ D (D g) z e₂ e₁ = 0 ∧
      |D (D g) z e₂ e₂| ≤ D (D g) z e₁ e₁ := by
  let H := D (D g) z
  have hsym : H e₂ e₁ = H e₁ e₂ := (hg.isSymmSndFDerivAt (by simp)).eq _ _
  have hmax (v : P) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) : |H v v| ≤ H e₁ e₁ := by
    change _ ≤ D (D g) z e₁ e₁
    rw [heq]
    exact (chartMaxNormalCurvature_horizontal e hg hz).2 ⟨v, hv, rfl⟩
  have h22 := hmax e₂ (by norm_num)
  let a := H e₁ e₁ - H e₂ e₂ + 1
  let b := H e₁ e₂
  have ha : 0 < a := by unfold a; linarith [(le_abs_self _).trans h22]
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  let v := a • e₁ + b • e₂
  have hv : (r⁻¹ • v).1 ^ 2 + (r⁻¹ • v).2 ^ 2 = 1 := by
    simp [v]
    rw [mul_pow, mul_pow, ← mul_add, ← hr2, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  have h := (le_abs_self _).trans (hmax _ hv)
  have hq : H v v ≤ H e₁ e₁ * (a ^ 2 + b ^ 2) := by
    rw [← hr2]
    simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← sq, inv_pow] at h
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hr)).mp h |>.trans_eq (mul_comm _ _)
  have he : H v v = a ^ 2 * H e₁ e₁ + 2 * a * b ^ 2 + b ^ 2 * H e₂ e₂ := by
    simp only [v, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
    unfold b
    ring
  have hzero : b = 0 := by
    by_contra hb
    have hpos := mul_pos (show 0 < a + 1 by linarith) (sq_pos_of_ne_zero hb)
    rw [he] at hq
    unfold a at hpos hq
    linarith only [hq, hpos]
  exact ⟨hzero, hsym.trans hzero, h22⟩

omit [FiniteDimensional ℝ E] in
/-- Both coordinates of the base and the height are bounded by ambient norm. -/
public theorem frameGraphParam_coord_norm_le (g : P → ℝ) (z : P) :
    ‖z‖ ≤ ‖frameGraphParam e g z‖ ∧ |g z| ≤ ‖frameGraphParam e g z‖ := by
  have h (i : Fin 3) : |⟪e i, frameGraphParam e g z⟫_ℝ| ≤ ‖frameGraphParam e g z‖ := by
    simpa only [e.orthonormal.norm_eq_one, one_mul] using
      abs_real_inner_le_norm (e i) (frameGraphParam e g z)
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  simpa [frameGraphParam, inner_add_right, real_inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal] using And.intro (And.intro (h 0) (h 1)) (h 2)

private theorem mapsTo_rotated_ball {A : P →L[ℝ] P}
    (his : ∀ w, (A w).1 ^ 2 + (A w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2)
    (hL : 0 < L) (z : P) :
    MapsTo A (ball z (2 * L)) (ball (A z) (3 * L)) := by
  intro y hy
  rw [mem_ball, dist_eq_norm, ← map_sub, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hw : ‖y - z‖ < 2 * L := by simpa [dist_eq_norm] using mem_ball.mp hy
  have h1 := (norm_fst_le (y-z)).trans_lt hw
  have h2 := (norm_snd_le (y-z)).trans_lt hw
  rw [Real.norm_eq_abs] at h1 h2
  have hs : (A (y-z)).1 ^ 2 + (A (y-z)).2 ^ 2 < (3 * L) ^ 2 := by
    rw [his]
    nlinarith [sq_abs (y-z).1, sq_abs (y-z).2, abs_nonneg (y-z).1, abs_nonneg (y-z).2]
  constructor
  · nlinarith [sq_abs (A (y-z)).1, sq_nonneg (A (y-z)).2]
  · nlinarith [sq_abs (A (y-z)).2, sq_nonneg (A (y-z)).1]

/-- A horizontal graph on a prescribed parameter ball and doubling only in the
ambient ball yield a principal graph at the radius used in the analytic estimate.
All points of the new graph come from the original one. -/
public theorem exists_principal_graph_of_ambient_curvature_doubling
    {q : E} {R : ℝ} (hq : ‖q‖ ≤ R) (hL : 0 < L) (hcap : L * k ≤ 1/256)
    (hg : IsClassicalShrinkerGraphOn g (ball z (3 * L)))
    (hp : frameGraphParam e g z = q) (hz : D g z = 0)
    (hc : chartMaxNormalCurvature (frameGraphParam e g) z = k)
    (hk : ∀ y ∈ ball z (3 * L), dist (frameGraphParam e g y) q < 4 * L →
      chartMaxNormalCurvature (frameGraphParam e g) y ≤ 2 * k) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ E) (w : P) (u : P → ℝ),
      ‖w‖ ≤ R ∧ |u w| ≤ R ∧ frameGraphParam b u w = q ∧
      frameGraphParam b u '' ball w (2 * L) ⊆ frameGraphParam e g '' ball z (3 * L) ∧
      IsClassicalShrinkerGraphOn u (ball w (2 * L)) ∧ D u w = 0 ∧
      D (D u) w e₁ e₁ = k ∧ D (D u) w e₁ e₂ = 0 ∧
      D (D u) w e₂ e₁ = 0 ∧ |D (D u) w e₂ e₂| ≤ k ∧
      (∀ y ∈ ball w L, ‖D (D u) y‖ ≤ 8 * k) ∧
      (∀ y ∈ ball w L, ‖D u y‖ < quantitativeCGrad ∧ dist (frameGraphParam b u y) q < 4 * L) := by
  have hgz := hg.1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  obtain ⟨b, A, w, u, hA, hw, his, heq, hu, hzero, h11, hcurv⟩ :=
    exists_frameGraphParam_first_eq_chartMaxNormalCurvature e hgz hz
  obtain ⟨hclass, htr⟩ := isClassicalShrinkerGraphOn_and_curvature_of_frame_change e
    isOpen_ball hg hA heq
  have hmap : MapsTo A (ball w (2 * L)) (ball z (3 * L)) := by
    rw [← hw]
    exact mapsTo_rotated_ball his hL w
  have hsub : ball w (2 * L) ⊆ A ⁻¹' ball z (3 * L) := hmap
  have hclass' : IsClassicalShrinkerGraphOn u (ball w (2 * L)) :=
    ⟨hclass.1.mono hsub, fun y hy ↦ hclass.2 y (hsub hy)⟩
  have hwq : frameGraphParam b u w = q := by rw [heq, comp_apply, hw, hp]
  have hbound := frameGraphParam_coord_norm_le b u w
  rw [hwq] at hbound
  have hdiag := frameGraphParam_principal_axes b hu hzero (h11.trans hcurv.symm)
  have hb := graph_bounds_of_ambient_curvature_doubling b hL hcap hclass'.1 hzero
    (by
      intro y hy hyq
      have hy' := hsub (ball_subset_ball (by linarith : L ≤ 2 * L) hy)
      rw [htr y hy']
      rw [hwq, heq, comp_apply] at hyq
      exact hk _ hy' hyq)
  refine ⟨b, w, u, hbound.1.trans hq, hbound.2.trans hq, hwq, ?_, hclass', hzero,
    h11.trans hc, hdiag.1, hdiag.2.1, hdiag.2.2.trans_eq (h11.trans hc),
    fun y hy ↦ (hb y hy).2.2, fun y hy ↦ ⟨(hb y hy).1, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨A y, hmap hy, (congrFun heq y).symm⟩
  · rw [← hwq]
    exact (hb y hy).2.1

end
end LeanGeometry.Ilmanen1995
