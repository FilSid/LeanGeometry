module

public import LeanGeometry.Ilmanen1995.PrescribedShrinker
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Planar comparison for the annular energy

Bridge from the polar integral to an ordinary unweighted integral in the
original graph coordinates. The comparison is one-sided: the polar annulus
maps into the closed product-norm ball, not onto that ball. -/

open Set Real Metric MeasureTheory

noncomputable section
namespace LeanGeometry.Ilmanen1995.PrescribedMode

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1, 0) : P)

private def rect := Ioc (1/2 : ℝ) 1 ×ˢ Ioo (-π) π
private def box := Icc (1/2 : ℝ) 1 ×ˢ Icc (-π) π

private theorem rect_sub : rect ⊆ box :=
  Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self

private theorem polar_le {f : P → ℝ} (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    IntegrableOn (fun p : P ↦ p.1 * f (polarCoord.symm p)) rect ∧
      (∫ p in rect, p.1 * f (polarCoord.symm p)) ≤ ∫ x, f x := by
  have hm : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Ioo
  have hinj : InjOn polarCoord.symm rect := by
    apply polarCoord.symm.injOn.mono
    rw [polarCoord.symm_source, polarCoord_target]
    exact fun p hp ↦ ⟨by show 0 < p.1; linarith [hp.1.1], hp.2⟩
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) hinj f).mp hi.integrableOn
    apply h.congr_fun _ hm
    intro p hp
    simp only [det_fderivPolarCoordSymm, abs_of_pos (by linarith [hp.1.1] : 0 < p.1), smul_eq_mul]
  apply le_trans _ (setIntegral_le_integral (s := polarCoord.symm '' rect) hi
    (Filter.Eventually.of_forall hn))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) hinj]
  apply le_of_eq
  apply setIntegral_congr_fun hm
  intro p hp
  simp only [det_fderivPolarCoordSymm, abs_of_pos (by linarith [hp.1.1] : 0 < p.1), smul_eq_mul]

variable {u : P → ℝ} {z : P} {L : ℝ}

private theorem shifted (z : P) (L r a : ℝ) :
    point z L r (a + π) = z - L • polarCoord.symm (r, a) := by
  ext <;> simp [point, dir, polarCoord_symm_apply] <;> ring

private theorem shifted_mem (z : P) (hL : 0 < L) {p : P} (hp : p ∈ box) :
    point z L p.1 (p.2 + π) ∈ closedBall z L := by
  have h : 0 < p.1 := by linarith [hp.1.1]
  have hn : ‖dir (p.2 + π)‖ ≤ 1 := by
    simp only [dir, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
  rw [mem_closedBall, dist_eq_norm, point, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos hL h)]
  exact (mul_le_of_le_one_right (mul_pos hL h).le hn).trans (mul_le_of_le_one_right hL.le hp.1.2)

private def integrand (u : P → ℝ) (z : P) (L : ℝ) (p : P) :=
  defect u z (point z L p.1 (p.2 + π)) ^ 2 / (L ^ 2 * p.1 ^ 3)

private theorem integrand_int (hL : 0 < L) (hc : ContinuousOn (defect u z) (closedBall z L)) :
    IntegrableOn (integrand u z L) rect := by
  have hp : Continuous (fun p : P ↦ point z L p.1 (p.2 + π)) := by unfold point dir; fun_prop
  have h := hc.comp hp.continuousOn (fun _ hp ↦ shifted_mem z hL hp)
  have hg : ContinuousOn (integrand u z L) box := by
    refine (h.pow 2).div (continuousOn_const.mul (continuous_fst.continuousOn.pow 3)) ?_
    intro p hp
    have hpos : 0 < p.1 := by linarith [hp.1.1]
    dsimp
    positivity
  exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set rect_sub

private theorem integral_rect (hi : IntegrableOn (integrand u z L) rect) :
    (∫ p in rect, integrand u z L p) = annulusEnergy u z L := by
  unfold rect at hi ⊢
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, annulusEnergy, intervalIntegral.integral_of_le (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  dsimp only
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  simp only [integrand]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_add_right
    (fun s ↦ defect u z (point z L r s) ^ 2) π, neg_add_cancel, ← two_mul]

/-- An unweighted planar radial defect bound suffices for the polar estimate.
The factor 16 comes from the inner radius `L/2`. -/
public theorem annulus_energy_le_defect_integral (hL : 0 < L)
    (hc : ContinuousOn (defect u z) (closedBall z L)) :
    L ^ 4 * annulusEnergy u z L ≤ 16 * ∫ x in closedBall z L, defect u z x ^ 2 := by
  let f := (closedBall z L).indicator (fun x ↦ defect u z x ^ 2)
  have hf : Integrable f := (integrable_indicator_iff measurableSet_closedBall).mpr
    ((hc.pow 2).integrableOn_compact (isCompact_closedBall _ _))
  let g (x : P) := f (z - L • x)
  have hg : Integrable g := (hf.comp_sub_left z).comp_smul hL.ne'
  have hg0 (x : P) : 0 ≤ g x := by
    unfold g f
    exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have he : (∫ x, g x) = (L ^ 2)⁻¹ * ∫ x in closedBall z L, defect u z x ^ 2 := by
    unfold g
    rw [volume.integral_comp_smul_of_nonneg (fun x ↦ f (z - x)) L (hR := hL.le),
      Module.finrank_prod, Module.finrank_self, integral_sub_left_eq_self, smul_eq_mul,
      show (1:ℕ)+1 = 2 by rfl, integral_indicator measurableSet_closedBall]
  have hi := integrand_int hL hc
  obtain ⟨hi', hle⟩ := polar_le hg hg0
  have hcomp : L ^ 2 * (∫ p in rect, integrand u z L p) ≤
      16 * ∫ p in rect, p.1 * g (polarCoord.symm p) := by
    rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_mono_on (hi.const_mul _) (hi'.const_mul _)
      (measurableSet_Ioc.prod measurableSet_Ioo)
    intro p hp
    have hpos : 0 < p.1 := by linarith [hp.1.1]
    have heq : g (polarCoord.symm p) = defect u z (point z L p.1 (p.2 + π)) ^ 2 := by
      unfold g f
      rw [← shifted z L p.1 p.2, indicator_of_mem (shifted_mem z hL (rect_sub hp))]
    rw [heq, integrand]
    field_simp
    have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hp.1.1.le 4
    linarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (defect u z (point z L p.1 (p.2 + π))))]
  rw [integral_rect hi] at hcomp
  have h := hcomp.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  rw [he] at h
  field_simp at h
  linarith

/-- Prescribed-radius improvement using just the original planar volume integral.
Here `η` controls the integral of the squared radial defect divided by `π L⁴`;
it is not an area ratio. No regularity of the Hessian beyond continuity is required. -/
public theorem shrinker_curvature_sq_le_of_planar_defect {b ε η : ℝ}
    (hL : 0 < L) (hb : 0 ≤ b) (hb' : b ≤ 1/256)
    (hu : IsClassicalShrinkerGraphOn u (ball z (2 * L))) (hz : D u z = 0)
    (hcurv : b = L * D (D u) z e₁ e₁)
    (hH : ∀ y ∈ ball z L, L * ‖D (D u) y‖ ≤ 8 * b)
    (hsize : L ^ 2 + L * ‖z‖ ≤ 1/1024) (hZ : L * |u z| ≤ ε) (hε : ε ≤ 1/1024)
    (hη : 0 ≤ η) (henergy : (∫ x in closedBall z L, defect u z x ^ 2) ≤ π * η * L ^ 4) :
    b ^ 2 ≤ ε ^ 2 + 2048 * η := by
  have hsub : closedBall z L ⊆ ball z (2 * L) := closedBall_subset_ball (by linarith)
  have hd := (hu.1.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hsub
  have hc : ContinuousOn (defect u z) (closedBall z L) :=
    (hd.clm_apply (continuousOn_id.sub continuousOn_const)).sub
      ((hu.1.continuousOn.mono hsub).sub continuousOn_const)
  have hbound : annulusEnergy u z L ≤ π * (16 * η) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < L ^ 4)
    linarith [annulus_energy_le_defect_integral hL hc]
  have h := shrinker_curvature_sq_le hL hb hb' hu hz hcurv hH hsize hZ hε
    (by positivity : 0 ≤ 16 * η) hbound
  linarith

/-- Conditional interior curvature estimate at the originally prescribed scale `s`.
The graph provider is called only at a scale on which `k` is already within a
factor two of the selected central value. Its rough bound is proportional to
that central value, with no decay in `η` or `ε` required. -/
public theorem selected_curvature_le {E : Type*} [MetricSpace E]
    {S : Set E} {p : E} {s R ε η δ : ℝ} {k : E → ℝ}
    (hS : IsCompact S) (hk : ContinuousOn k S)
    (hs : 0 < s) (hsR : s ≤ R) (hsmall : s * R ≤ ε) (hε : ε ≤ 1/1024)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512) (herr : ε ^ 2 + 2048 * η ≤ δ ^ 2)
    (hchart : ∀ q ∈ S, ∀ L : ℝ, 0 < L → 256 * L ≤ s / 2 - dist q p →
      0 < k q → L * k q ≤ 1/256 →
      (∀ y ∈ S ∩ ball q (8 * L), k y ≤ 2 * k q) →
      ∃ (z : P) (u : P → ℝ), ‖z‖ ≤ R ∧ |u z| ≤ R ∧
        IsClassicalShrinkerGraphOn u (ball z (2 * L)) ∧ D u z = 0 ∧
        D (D u) z e₁ e₁ = k q ∧ (∀ y ∈ ball z L, ‖D (D u) y‖ ≤ 8 * k q) ∧
        (∫ y in closedBall z L, defect u z y ^ 2) ≤ π * η * L ^ 4) :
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
  obtain ⟨z, u, hz, hv, hu, hzero, heq, hH, hE⟩ := hchart q hq.1 L hL hsize hkq hcap hloc
  have hLs : 2 * L ≤ s := by
    unfold d at hsize
    linarith [show 0 ≤ dist q p from dist_nonneg]
  have hLR : 2 * L * R ≤ ε :=
    (mul_le_mul_of_nonneg_right hLs (hs.le.trans hsR)).trans hsmall
  have hpos : L ^ 2 + L * ‖z‖ ≤ 1 / 1024 := by
    have hle : L ≤ R := by linarith
    linarith [mul_le_mul_of_nonneg_left hz hL.le, mul_le_mul_of_nonneg_left hle hL.le]
  have hh : L * |u z| ≤ ε := by
    linarith [mul_le_mul_of_nonneg_left hv hL.le, mul_nonneg hL.le (hs.le.trans hsR)]
  have hsq : (L * k q) ^ 2 ≤ δ ^ 2 := by
    apply le_trans _ herr
    refine shrinker_curvature_sq_le_of_planar_defect hL (mul_pos hL hkq).le hcap hu hzero
      (by rw [heq]) ?_ hpos hh hε hη hE
    intro y hy
    linarith [mul_le_mul_of_nonneg_left (hH y hy) hL.le]
  have hb : L * k q ≤ δ := by nlinarith
  have hbound : K ≤ 512 * δ := by
    have h1 : L * k q ≤ 1/512 := hb.trans hδ'
    linarith [mul_le_mul_of_nonneg_right h1 hK.le]
  linarith [mul_le_mul_of_nonneg_right hx' hkx.le]

end LeanGeometry.Ilmanen1995.PrescribedMode
