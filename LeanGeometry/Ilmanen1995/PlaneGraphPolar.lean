module

public import LeanGeometry.Ilmanen1995.PlaneGraphOscillation
public import LeanGeometry.Ilmanen1995.PrescribedPolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Prescribed curvature improvement for two-graphs in any ambient dimension

Use the unit ambient direction of one maximal second derivative at the
center. The directional trace oscillation retains the scalar constants.
-/

namespace LeanGeometry.Ilmanen1995.PrescribedMode
open Set Function Real Metric MeasureTheory
open scoped InnerProductSpace
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1,0) : P)
local notation "e₂" => ((0,1) : P)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : P → E} {z : P} {e : Fin 2 → E} {L b : ℝ}

private theorem plane_graph_direction (hL : 0 < L)
    (hF : IsPlaneShrinkerGraphOn e F (ball z (2 * L))) (hz : D F z = planeLift e)
    (hk : 0 < ‖D (D F) z e₁ e₁‖) :
    ∃ n : E, ‖n‖ = 1 ∧ D ((innerSL ℝ n) ∘ F) z = 0 ∧
      D (D ((innerSL ℝ n) ∘ F)) z e₁ e₁ = ‖D (D F) z e₁ e₁‖ ∧
      traceH ((innerSL ℝ n) ∘ F) z + ⟪n,F z⟫_ℝ / 2 = 0 := by
  let w := D (D F) z e₁ e₁
  let n := ‖w‖⁻¹ • w
  have hn : ‖n‖ = 1 := by
    rw [show n = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
      inv_mul_cancel₀ hk.ne']
  have hz' : z ∈ ball z (2 * L) := mem_ball_self (by positivity)
  have hv : planeCoords e n = 0 := by
    simp only [n,w,map_smul,hF.planeCoords_hessian isOpen_ball hz',smul_zero]
  have hzero (v) : ⟪n,D F z v⟫_ℝ = 0 := by
    have h₀ : ⟪e 0,n⟫_ℝ = 0 := congrArg Prod.fst hv
    have h₁ : ⟪e 1,n⟫_ℝ = 0 := congrArg Prod.snd hv
    rw [hz, real_inner_comm, planeLift_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, h₀, h₁, mul_zero, mul_zero, zero_add]
  have hc := hF.2.1.contDiffAt (isOpen_ball.mem_nhds hz')
  refine ⟨n, hn, ?_, ?_, ?_⟩
  · rw [((innerSL ℝ n).hasFDerivAt.comp z
      (hc.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext hzero
  · rw [hessian_comp_plane_graph _ hc]
    change ⟪‖w‖⁻¹ • w,w⟫_ℝ = ‖w‖
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hk.ne',one_mul]
  · simpa only [inner_sub_right, hzero, sub_zero] using plane_graph_center_trace hL hF hz hn

/-- Curvature control at a fixed scale from the ordinary planar integrals
of the directional radial defects, with dimension-independent constants. -/
public theorem plane_curvature_sq_le_of_planar_defect {ε η : ℝ}
    (hL : 0 < L) (hb : 0 ≤ b) (hb' : b ≤ 1/256)
    (hF : IsPlaneShrinkerGraphOn e F (ball z (2 * L))) (hz : D F z = planeLift e)
    (hcurv : b = L * ‖D (D F) z e₁ e₁‖)
    (hH : ∀ y ∈ ball z L, L * ‖D (D F) y‖ ≤ 8 * b)
    (hsize : L ^ 2 + L * ‖z‖ ≤ 1/1024) (hZ : L * ‖F z‖ ≤ ε)
    (hη : 0 ≤ η) (henergy : ∀ n : E, ‖n‖ = 1 →
      (∫ x in closedBall z L, defect ((innerSL ℝ n) ∘ F) z x ^ 2) ≤ π * η * L ^ 4) :
    b ^ 2 ≤ ε ^ 2 + 2048 * η := by
  rcases le_or_gt b ε with h | h
  · linarith [pow_le_pow_left₀ hb h 2]
  have hp := lt_of_le_of_lt ((mul_nonneg hL.le (norm_nonneg _)).trans hZ) h
  have hk : 0 < ‖D (D F) z e₁ e₁‖ := pos_of_mul_pos_right (hcurv ▸ hp) hL.le
  obtain ⟨n, hn, ht, hK, hT⟩ := plane_graph_direction hL hF hz hk
  let u := (innerSL ℝ n) ∘ F
  have hu : ContDiffOn ℝ 2 u (ball z (2*L)) := (innerSL ℝ n).contDiff.comp_contDiffOn hF.2.1
  have hsub : closedBall z L ⊆ ball z (2 * L) := closedBall_subset_ball (by linarith)
  have hd := (hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hsub
  have hc : ContinuousOn (defect u z) (closedBall z L) :=
    (hd.clm_apply (continuousOn_id.sub continuousOn_const)).sub
      ((hu.continuousOn.mono hsub).sub continuousOn_const)
  have hs (r : ℝ) (hr : r ∈ Ioo (-2 : ℝ) 2) (s : ℝ) :
      ContDiffAt ℝ 2 u (point z L r s) := by
    apply hu.contDiffAt (isOpen_ball.mem_nhds _)
    have hd' : ‖dir s‖ ≤ 1 :=
      max_le (abs_cos_le_one _) (abs_sin_le_one _)
    rw [mem_ball, dist_eq_norm, point, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hL, mul_comm 2]
    exact (mul_le_of_le_one_right (by positivity) hd').trans_lt
      (mul_lt_mul_of_pos_left (abs_lt.mpr hr) hL)
  have hgap : 3 * b / 2 ≤ L * (D (D u) z e₁ e₁ - D (D u) z e₂ e₂) := by
    have hheight := (neg_le_abs _).trans (abs_real_inner_le_norm n (F z))
    rw [hn, one_mul] at hheight
    change traceH u z + _ = 0 at hT
    unfold traceH at hT
    change D (D u) z e₁ e₁ = _ at hK
    linarith only [hcurv, congrArg (L * ·) hK, congrArg (L * ·) hT,
      mul_le_mul_of_nonneg_left hheight hL.le, hZ, h]
  have hlow := annulus_energy_lower hs ht hL hb hgap
    (fun _ hr s ↦ plane_graph_trace_oscillation hL hp hb' hF hz hH hsize hn hr s)
  have hbound : annulusEnergy u z L ≤ π * (16 * η) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < L ^ 4)
    linarith [annulus_energy_le_defect_integral hL hc,henergy n hn]
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hlow,hbound,mul_nonneg pi_pos.le (sq_nonneg ε)]

/-- Interior estimate from two-dimensional plane graphs in arbitrary
codimension at the selected scale. -/
public theorem selected_plane_curvature_le
    {S : Set E} {p : E} {s R ε η δ : ℝ} {k : E → ℝ}
    (hS : IsCompact S) (hk : ContinuousOn k S)
    (hs : 0 < s) (hsR : s ≤ R) (hsmall : s * R ≤ ε) (hε : ε ≤ 1/1024)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512) (herr : ε ^ 2 + 2048 * η ≤ δ ^ 2)
    (hchart : ∀ q ∈ S, ∀ L : ℝ, 0 < L → 256 * L ≤ s / 2 - dist q p →
      0 < k q → L * k q ≤ 1/256 →
      (∀ y ∈ S ∩ ball q (8 * L), k y ≤ 2 * k q) →
      ∃ (e : Fin 2 → E) (F : P → E), let z := planeCoords e q
        F z = q ∧ ‖q‖ ≤ R ∧ IsPlaneShrinkerGraphOn e F (ball z (2 * L)) ∧
        D F z = planeLift e ∧ ‖D (D F) z e₁ e₁‖ = k q ∧
        (∀ y ∈ ball z L, ‖D (D F) y‖ ≤ 8 * k q) ∧
        ∀ n : E, ‖n‖ = 1 →
          (∫ y in closedBall z L, defect ((innerSL ℝ n) ∘ F) z y ^ 2) ≤ π * η * L ^ 4) :
    ∀ x ∈ S ∩ ball p (s/4), s * k x ≤ 2048 * δ := by
  intro x hx
  let d (y : E) := s / 2 - dist y p
  have hd : Continuous d := by unfold d; fun_prop
  have hx' : s / 4 ≤ d x := by
    unfold d
    linarith [mem_ball.mp hx.2]
  by_cases h : k x ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hs.le h).trans (by positivity)
  have hkx : 0 < k x := lt_of_not_ge h
  let A := S ∩ closedBall p (s/2)
  have hxA : x ∈ A := ⟨hx.1, mem_closedBall.mpr (by linarith [mem_ball.mp hx.2])⟩
  have hc : ContinuousOn (fun y ↦ d y * k y) A :=
    hd.continuousOn.mul (hk.mono inter_subset_left)
  obtain ⟨q, hq, hm⟩ := (hS.inter_right isClosed_closedBall).exists_isMaxOn ⟨x, hxA⟩ hc
  let K := d q * k q
  have hmax : d x * k x ≤ K := hm hxA
  have hK : 0 < K := lt_of_lt_of_le (mul_pos (by linarith : 0 < d x) hkx) hmax
  have hdq : 0 ≤ d q := sub_nonneg.mpr (mem_closedBall.mp hq.2)
  have hkq : 0 < k q := pos_of_mul_pos_right hK hdq
  have hdq' : 0 < d q := pos_of_mul_pos_left hK hkq.le
  let L := d q / (256 * (1 + K))
  have hL : 0 < L := by unfold L; positivity
  have he : 256 * L * (1 + K) = d q := by
    unfold L
    field_simp
  have hsize : 256 * L ≤ d q := by linarith [mul_pos hL hK]
  have he' : 256 * (L * k q) * (1 + K) = K := by
    calc _ = (256 * L * (1 + K)) * k q := by ring
         _ = K := by rw [he]
  have hcap : L * k q ≤ 1/256 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + K)
    linarith
  have hloc : ∀ y ∈ S ∩ ball q (8 * L), k y ≤ 2 * k q := by
    intro y hy
    have hdy : d q / 2 ≤ d y := by
      have hh : d q - d y ≤ dist y q := by
        unfold d
        linarith [dist_triangle y q p]
      linarith [mem_ball.mp hy.2]
    have hyA : y ∈ A := by
      refine ⟨hy.1, mem_closedBall.mpr ?_⟩
      unfold d at hdy hdq'
      linarith
    have hm' : d y * k y ≤ d q * k q := hm hyA
    apply le_of_mul_le_mul_left _ (by linarith : 0 < d y)
    linarith [mul_le_mul_of_nonneg_right hdy hkq.le]
  obtain ⟨e, F, hFz, hv, hu, hzero, heq, hH, hE⟩ := hchart q hq.1 L hL hsize hkq hcap hloc
  let z := planeCoords e q
  have hz := (norm_planeCoords_le hu.1 q).trans hv
  have hLs : 2 * L ≤ s := by
    unfold d at hsize
    linarith [show 0 ≤ dist q p from dist_nonneg]
  have hLR : 2 * L * R ≤ ε :=
    (mul_le_mul_of_nonneg_right hLs (hs.le.trans hsR)).trans hsmall
  have hpos : L ^ 2 + L * ‖z‖ ≤ 1 / 1024 := by
    have hle : L ≤ R := by linarith
    linarith [mul_le_mul_of_nonneg_left hz hL.le, mul_le_mul_of_nonneg_left hle hL.le]
  have hh : L * ‖F z‖ ≤ ε := by
    rw [show F z = q from hFz]
    linarith [mul_le_mul_of_nonneg_left hv hL.le, mul_nonneg hL.le (hs.le.trans hsR)]
  have hsq : (L * k q) ^ 2 ≤ δ ^ 2 := by
    apply le_trans _ herr
    refine plane_curvature_sq_le_of_planar_defect hL (mul_pos hL hkq).le hcap hu hzero
      (by rw [heq]) ?_ hpos hh hη hE
    intro y hy
    linarith [mul_le_mul_of_nonneg_left (hH y hy) hL.le]
  have hb : L * k q ≤ δ := by nlinarith
  have hbound : K ≤ 512 * δ := by
    have h1 : L * k q ≤ 1/512 := hb.trans hδ'
    linarith [mul_le_mul_of_nonneg_right h1 hK.le]
  linarith [mul_le_mul_of_nonneg_right hx' hkx.le]

end LeanGeometry.Ilmanen1995.PrescribedMode
