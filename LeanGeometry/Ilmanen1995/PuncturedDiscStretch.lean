module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import LeanGeometry.Ilmanen1995.SmoothRadialCutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-! # Stretching an open annulus onto the punctured disc

For the end charts in Step 4 of Ilmanen (1995), Theorem 1(iii), the inner radius
in disc coordinates is the excision radius divided by the radius of the end.
We translate the inner radii and smoothly turn off the translation before the
outer collar. The resulting diffeomorphism is a local ingredient for gluing.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped ContDiff

private theorem exists_stretchRadius {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ∃ ρ : ℝ ≃o ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ ρ.symm ∧ ρ a = 0 ∧
      (∀ r ≤ 1 / 2, ρ r = r - a) ∧ (∀ r ≥ 3 / 4, ρ r = r) ∧
      ∀ r, r - a ≤ ρ r ∧ ρ r ≤ r := by
  obtain ⟨χ, hχ, hbounds, hinner, houter, hderiv⟩ :=
    exists_smooth_antitone_cutoff (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
  let f (r : ℝ) := r - a * χ r
  have hf : ContDiff ℝ ∞ f := contDiff_id.sub (contDiff_const.mul hχ)
  have hf' (r : ℝ) : HasDerivAt f (1 - a * deriv χ r) r :=
    (hasDerivAt_id' r).sub (((hχ.differentiable (by simp) r).hasDerivAt).const_mul a)
  have hpos (r : ℝ) : 0 < 1 - a * deriv χ r :=
    sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ha.le (hderiv r)).trans_lt zero_lt_one)
  have hmono : StrictMono f := strictMono_of_deriv_pos fun r ↦ by
    rw [(hf' r).deriv]
    exact hpos r
  have hgap (r : ℝ) : r - a ≤ f r ∧ f r ≤ r :=
    ⟨sub_le_sub_left (mul_le_of_le_one_right ha.le (hbounds r).2) r,
      sub_le_self _ (mul_nonneg ha.le (hbounds r).1)⟩
  have hsurj : Surjective f := by
    intro r
    have hr : r ∈ Icc (f r) (f (r + a)) :=
      ⟨(hgap r).2, by simpa only [add_sub_cancel_right] using (hgap (r + a)).1⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (le_add_of_nonneg_right ha.le)
      hf.continuous.continuousOn hr
    exact ⟨s, hs⟩
  let ρ := hmono.orderIsoOfSurjective f hsurj
  have hin (r : ℝ) (hr : r ≤ 1 / 2) : ρ r = r - a := by
    change r - a * χ r = _
    rw [hinner r hr, mul_one]
  refine ⟨ρ, hf, ?_, (hin a ha'.le).trans (sub_self _), hin, ?_, hgap⟩
  · exact ρ.toHomeomorph.contDiff_symm_deriv (fun r ↦ (hpos r).ne') hf' hf
  · intro r hr
    change r - a * χ r = _
    rw [houter r hr, mul_zero, sub_zero]

private noncomputable def stretchAlongRay (ρ : ℝ ≃o ℝ) (z : ℂ) : ℂ :=
  (ρ ‖z‖ / ‖z‖) • z

private theorem contDiffOn_stretchAlongRay {a : ℝ} (ha : 0 ≤ a)
    {ρ : ℝ ≃o ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiffOn ℝ ∞ (stretchAlongRay ρ) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < 1} := by
  intro z hz
  have hz' := ha.trans_lt hz.1
  have hn : ContDiffAt ℝ ∞ norm z := contDiffAt_norm ℝ (norm_pos_iff.mp hz')
  exact (((hρ.contDiffAt.comp z hn).div hn hz'.ne').smul contDiffAt_id).contDiffWithinAt

private theorem stretchAlongRay_mapsTo_inv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ρ : ℝ ≃o ℝ} (hρ : ρ a = b) (h₁ : ρ 1 = 1) :
    MapsTo (stretchAlongRay ρ) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < 1}
      {z : ℂ | b < ‖z‖ ∧ ‖z‖ < 1} ∧
    LeftInvOn (stretchAlongRay ρ.symm) (stretchAlongRay ρ)
      {z : ℂ | a < ‖z‖ ∧ ‖z‖ < 1} := by
  have aux (z : ℂ) (hz : a < ‖z‖ ∧ ‖z‖ < 1) :
      (b < ‖stretchAlongRay ρ z‖ ∧ ‖stretchAlongRay ρ z‖ < 1) ∧
      stretchAlongRay ρ.symm (stretchAlongRay ρ z) = z := by
    have hz' := ha.trans_lt hz.1
    have hl : b < ρ ‖z‖ := hρ ▸ ρ.strictMono hz.1
    have hr : ρ ‖z‖ < 1 := (ρ.strictMono hz.2).trans_eq h₁
    have hp := hb.trans_lt hl
    have hn : ‖stretchAlongRay ρ z‖ = ρ ‖z‖ := by
      rw [stretchAlongRay, norm_smul, Real.norm_of_nonneg (div_pos hp hz').le,
        div_mul_cancel₀ _ hz'.ne']
    refine ⟨by rw [hn]; exact ⟨hl, hr⟩, ?_⟩
    rw [stretchAlongRay, hn, ρ.symm_apply_apply, stretchAlongRay, smul_smul,
      div_mul_div_cancel₀ hp.ne', div_self hz'.ne', one_smul]
  exact ⟨fun z hz ↦ (aux z hz).1, fun z hz ↦ (aux z hz).2⟩

/-- Stretch an annular end onto the punctured disc by a smooth radial diffeomorphism.
Both directions fix every point of the outer collar. The exact inner translation and
the displacement bound hold with no uniform positive lower bound on the excision ratio. -/
public theorem exists_puncturedDisc_stretch {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = {z : ℂ | a < ‖z‖ ∧ ‖z‖ < 1} ∧
      e.target = Metric.ball (0 : ℂ) 1 \ {0} ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z, 3 / 4 ≤ ‖z‖ → e z = z ∧ e.symm z = z) ∧
      ∃ ρ : ℝ ≃o ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ ρ.symm ∧ ρ a = 0 ∧
        (∀ r ≤ 1 / 2, ρ r = r - a) ∧ (∀ r ≥ 3 / 4, ρ r = r) ∧
        (∀ r, r - a ≤ ρ r ∧ ρ r ≤ r) ∧
        ∀ z, e z = (ρ ‖z‖ / ‖z‖) • z ∧ e.symm z = (ρ.symm ‖z‖ / ‖z‖) • z := by
  obtain ⟨ρ, hρ, hρ', ha₀, hin, hout, hgap⟩ := exists_stretchRadius ha ha'
  have h₁ := hout 1 (by norm_num)
  obtain ⟨hsto, hleft⟩ := stretchAlongRay_mapsTo_inv ha.le le_rfl ha₀ h₁
  obtain ⟨htos, hright⟩ := stretchAlongRay_mapsTo_inv le_rfl ha.le
    (ρ.symm_apply_eq.mpr ha₀.symm) (ρ.symm_apply_eq.mpr h₁.symm)
  have hs := contDiffOn_stretchAlongRay ha.le hρ
  have ht := contDiffOn_stretchAlongRay le_rfl hρ'
  let e : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := stretchAlongRay ρ
      invFun := stretchAlongRay ρ.symm
      source := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < 1}
      target := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
      map_source' := hsto
      map_target' := htos
      left_inv' := hleft
      right_inv' := hright
      continuousOn_toFun := hs.continuousOn
      continuousOn_invFun := ht.continuousOn
      open_source := (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
      open_target := (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const) }
  refine ⟨e, rfl, ?_, hs, ht, ?_, ρ, hρ, hρ', ha₀, hin, hout, hgap, fun _ ↦ ⟨rfl, rfl⟩⟩
  · ext z
    change 0 < ‖z‖ ∧ ‖z‖ < 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 \ {0}
    simp only [mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff, norm_pos_iff,
      ne_eq, and_comm]
  · intro z hz
    have hn : ‖z‖ ≠ 0 := ((show (0 : ℝ) < 3 / 4 by norm_num).trans_le hz).ne'
    have hf := hout _ hz
    have hg := ρ.symm_apply_eq.mpr hf.symm
    change stretchAlongRay ρ z = z ∧ stretchAlongRay ρ.symm z = z
    rw [stretchAlongRay, stretchAlongRay, hf, hg, div_self hn, one_smul, and_self]

end LeanGeometry.Ilmanen1995
