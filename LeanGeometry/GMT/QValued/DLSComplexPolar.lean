module

public import LeanGeometry.GMT.QValued.DLSComplexWirtinger
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Disk integrals with angle in (0, 2π)

The unit disk in the source plane is parametrized by the rectangle
(0,1) × (0,2π) up to a null set. The coordinates are chosen to agree
with the cut used for the Sobolev loops of Proposition 1.5.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝓡" => (Set.prod (Ioo (0:ℝ) 1) (Ioo 0 𝓛))

/-- Argument with values in (0,2π]. -/
@[expose] def dlsAngle (z : ℂ) := Complex.arg (-z) + Real.pi

/-- Unit circle in complex notation. -/
@[expose] def dlsPhase (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)

theorem dlsPhase_zero : dlsPhase 0 = 1 := by simp [dlsPhase]

theorem dlsPhase_period : dlsPhase 𝓛 = 1 := by simp [dlsPhase,Complex.exp_two_pi_mul_I]

theorem dlsPhase_norm (t : ℝ) : ‖dlsPhase t‖ = 1 := by simp [dlsPhase]

theorem dlsPhase_smooth : ContDiff ℝ ∞ dlsPhase := by
  change ContDiff ℝ ∞ (fun t => Complex.exp (Complex.ofRealCLM t * Complex.I))
  fun_prop

theorem dlsAngle_mem (z : ℂ) : dlsAngle z ∈ Ioc 0 𝓛 := by
  unfold dlsAngle
  constructor <;> linarith [Complex.neg_pi_lt_arg (-z),Complex.arg_le_pi (-z)]

theorem dlsPhase_dlsAngle (z : ℂ) : (‖z‖:ℂ) * dlsPhase (dlsAngle z) = z := by
  unfold dlsPhase dlsAngle
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I,← mul_assoc,
    ← norm_neg z,Complex.norm_mul_exp_arg_mul_I]
  ring

theorem dlsAngle_phase {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioc 0 𝓛) :
    dlsAngle ((r:ℂ) * dlsPhase t) = t := by
  have he : -(dlsPhase t) = dlsPhase (t - Real.pi) := by
    unfold dlsPhase
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,Complex.exp_pi_mul_I,div_neg_eq_neg_div,div_one]
  have ht' : t - Real.pi ∈ Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [ht.1,ht.2]
  rw [dlsAngle,← mul_neg,he,dlsPhase,Complex.exp_mul_I,
    Complex.arg_mul_cos_add_sin_mul_I hr ht', sub_add_cancel]

private theorem polar_eq (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm (polarCoord.symm p) = (p.1:ℂ) * dlsPhase p.2 := by
  rw [Complex.measurableEquivRealProd_symm_polarCoord_symm_apply,Complex.polarCoord_symm_apply,
    dlsPhase,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

private theorem polar_inj : InjOn polarCoord.symm 𝓡 := by
  intro p hp q hq he
  have he' := congrArg Complex.measurableEquivRealProd.symm he
  rw [polar_eq,polar_eq] at he'
  ext
  · have hn := congrArg norm he'
    rwa [norm_mul,norm_mul,dlsPhase_norm,dlsPhase_norm,mul_one,mul_one,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp.1.1,abs_of_pos hq.1.1] at hn
  · have ha := congrArg dlsAngle he'
    rwa [dlsAngle_phase hp.1.1 (Ioo_subset_Ioc_self hp.2),
      dlsAngle_phase hq.1.1 (Ioo_subset_Ioc_self hq.2)] at ha

private theorem polar_image :
    volume.restrict (polarCoord.symm '' 𝓡) =
      volume.restrict (Complex.measurableEquivRealProd.symm ⁻¹' 𝔻) := by
  let e := Complex.measurableEquivRealProd.symm
  have hme := Complex.volume_preserving_equiv_real_prod.symm
  have hs : ∀ᵐ p : ℝ × ℝ, -e p ∈ Complex.slitPlane :=
    hme.quasiMeasurePreserving.ae
      ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae dls_ae_slitPlane)
  apply Measure.restrict_congr_set
  filter_upwards [hs] with p hp
  apply propext
  change p ∈ polarCoord.symm '' 𝓡 ↔ e p ∈ 𝔻
  rw [mem_ball,dist_zero_right]
  constructor
  · rintro ⟨q,hq,rfl⟩
    unfold e
    rw [polar_eq,norm_mul,dlsPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq.1.1]
    exact hq.1.2
  · intro h
    obtain ⟨hne,hz⟩ := Complex.mem_slitPlane_iff_arg.mp hp
    have hr : 0 < ‖e p‖ := norm_pos_iff.mpr (neg_ne_zero.mp hz)
    have ht : dlsAngle (e p) < 𝓛 := by
      unfold dlsAngle
      linarith [(Complex.arg_le_pi _).lt_of_ne hne]
    refine ⟨(‖e p‖,dlsAngle (e p)),⟨⟨hr,h⟩,(dlsAngle_mem _).1,ht⟩,
      Complex.measurableEquivRealProd.symm.injective ?_⟩
    rw [polar_eq]
    exact dlsPhase_dlsAngle (e p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Change of variables from the disk to the polar rectangle. -/
theorem dls_polar_disk (g : ℂ → E) :
    let G (p : ℝ × ℝ) := p.1 • g ((p.1:ℂ) * dlsPhase p.2)
    (IntegrableOn g 𝔻 ↔ IntegrableOn G 𝓡) ∧
    (∫ z in 𝔻, g z) = ∫ p in 𝓡, G p := by
  intro G
  let e := Complex.measurableEquivRealProd.symm
  have hme := Complex.volume_preserving_equiv_real_prod.symm
  have h₁ := hme.integrableOn_comp_preimage e.measurableEmbedding (s := 𝔻) (f := g)
  have h₂ := (hme.restrict_preimage (measurableSet_ball (x := (0:ℂ)) (ε:=1))).integral_comp
    e.measurableEmbedding g
  have hd (p : ℝ × ℝ) (_ : p ∈ 𝓡) :=
    (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt (s := 𝓡)
  have hS : MeasurableSet 𝓡 := measurableSet_Ioo.prod measurableSet_Ioo
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd polar_inj (g ∘ e)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hS hd polar_inj (g ∘ e)
  have hc : EqOn (fun p => |(fderivPolarCoordSymm p).det| • (g ∘ e) (polarCoord.symm p)) G 𝓡 := by
    intro p hp
    simp only [Function.comp_apply,e,polar_eq,det_fderivPolarCoordSymm,abs_of_pos hp.1.1,G]
  unfold IntegrableOn at hi
  rw [polar_image] at hi he
  refine ⟨h₁.symm.trans (hi.trans ?_), h₂.symm.trans (he.trans (setIntegral_congr_fun hS hc))⟩
  exact ⟨fun h => IntegrableOn.congr_fun h hc hS,fun h => IntegrableOn.congr_fun h hc.symm hS⟩


theorem dls_polar_measure :
    volume.restrict 𝓡 =
      (volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict 𝓘) := by
  rw [← restrict_Ioo_eq_restrict_Icc,← restrict_Ioo_eq_restrict_Icc,Measure.prod_restrict]
  rfl

theorem dlsAngle_integral (g : ℝ → E) :
    (∫ z in 𝔻, g (dlsAngle z)) = (1/2 : ℝ) • ∫ t in 𝓘, g t := by
  rw [(dls_polar_disk (fun z => g (dlsAngle z))).2]
  trans ∫ p in 𝓡, p.1 • g p.2
  · refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    intro p hp
    simp only [dlsAngle_phase hp.1.1 (Ioo_subset_Ioc_self hp.2)]
  · rw [dls_polar_measure, integral_prod_smul (fun t : ℝ => t) g]
    congr 1
    rw [← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num

theorem dlsAngle_integrable {g : ℝ → E} (hg : IntegrableOn g 𝓘) :
    IntegrableOn (g ∘ dlsAngle) 𝔻 := by
  apply (dls_polar_disk _).1.mpr
  have h : IntegrableOn (fun p => p.1 • g p.2) 𝓡 := by
    unfold IntegrableOn
    rw [dls_polar_measure]
    have hid : IntegrableOn (fun x : ℝ => x) (Icc 0 1) := continuous_id.integrableOn_Icc
    exact hid.smul_prod hg
  refine h.congr_fun ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p hp
  simp only [Function.comp_apply,dlsAngle_phase hp.1.1 (Ioo_subset_Ioc_self hp.2)]

theorem dlsAngle_memLp {g : ℝ → E} (hg : MemLp g 2 (volume.restrict 𝓘)) :
    MemLp (g ∘ dlsAngle) 2 (volume.restrict 𝔻) := by
  have h := dlsAngle_integrable (hg.integrable (by norm_num))
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
    (dlsAngle_integrable ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg))

end LeanGeometry.QValued
