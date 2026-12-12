module

public import LeanGeometry.GMT.QValued.DLSComplexWeak

/-! # Transfer of L² and weak differential energy under complex powers

For the proof of DLS (3.24), the Jacobian is bounded on the unit disk.
Pulling a square-integrable function down therefore preserves L². For an
invariant weak differential, conformality gives the exact energy ratio.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric TauCeti TopologicalSpace
open scoped ENNReal

local notation "𝔻" => (ball (0:ℂ) 1)
local notation "μ" => (volume.restrict 𝔻)

variable {Q : ℕ} {E : Type*} [NormedAddCommGroup E]

section
variable [NormedSpace ℝ E]

/-- The absolute value of the real Jacobian of the power map. -/
@[expose] def dlsPowerJac (Q : ℕ) (z : ℂ) : ℝ := ‖(Q:ℂ) * z^(Q-1)‖^2

theorem dlsPowerJac_le {z : ℂ} (hz : z ∈ 𝔻) (Q : ℕ) : dlsPowerJac Q z ≤ (Q:ℝ)^2 := by
  rw [mem_ball,dist_zero_right] at hz
  rw [dlsPowerJac,norm_mul,norm_pow,Complex.norm_natCast]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz.le)) 2

/-- The power-map substitution formula for one sector. -/
theorem dlsPowerJac_sector (i : Fin Q) (g : ℂ → E) :
    (IntegrableOn g 𝔻 ↔ IntegrableOn (fun z => dlsPowerJac Q z • g (z^Q)) (dlsRootSector i)) ∧
    (∫ z in dlsRootSector i, dlsPowerJac Q z • g (z^Q)) = ∫ x in 𝔻, g x := by
  have hd (z : ℂ) (_ : z ∈ dlsRootSector i) :=
    (dlsPower_hasFDerivAt Q z).hasFDerivWithinAt (s := dlsRootSector i)
  have hS := dlsRootSector_measurable i
  have hinj := dlsRootSector_injOn i
  have h₁ := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd hinj g
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul volume hS hd hinj g
  have he (x : ℝ) : |x^2| = x^2 := abs_of_nonneg (sq_nonneg _)
  simpa only [IntegrableOn,dlsRootSector_image,dlsPowerDifferential_det,he,dls_disk_restrict_ne,dlsPowerJac] using And.intro h₁ h₂.symm

/-- The polynomial covers the disk with degree Q. -/
theorem dlsPowerJac_integral {g : ℂ → E} (hQ : 0 < Q) (hg : IntegrableOn g 𝔻) :
    (∫ z in 𝔻, dlsPowerJac Q z • g (z^Q)) = (Q:ℝ) • ∫ x in 𝔻, g x := by
  have hi (i : Fin Q) := (dlsPowerJac_sector i g).1.mp hg
  rw [← dls_disk_restrict_ne,← dlsRootSector_union hQ,
    integral_iUnion_fintype dlsRootSector_measurable dlsRootSector_disjoint hi]
  simp only [(dlsPowerJac_sector _ g).2,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Nat.cast_smul_eq_nsmul,dlsRootSector_union hQ,dls_disk_restrict_ne]

end

theorem dlsPowerJac_memLp {g : ℂ → E} (hQ : 0 < Q) (hg : MemLp (fun z : ℂ => g (z^Q)) 2 μ) :
    MemLp g 2 μ := by
  let i : Fin Q := ⟨0,hQ⟩
  have hm : AEStronglyMeasurable g μ := by
    have h := hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (dlsRootBranch_quasiMeasurePreserving i)
    simpa only [Function.comp_def,dlsRootBranch_pow] using h
  rw [memLp_two_iff_integrable_sq_norm hm]
  apply (dlsPowerJac_sector i (fun z => ‖g z‖^2)).1.mpr
  have hh : Integrable (fun z => dlsPowerJac Q z * ‖g (z^Q)‖^2) μ := by
    refine ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).bdd_mul
      (show Continuous (dlsPowerJac Q) by unfold dlsPowerJac; fun_prop).aestronglyMeasurable
      (c := (Q:ℝ)^2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ dlsPowerJac Q z from sq_nonneg _)]
    exact dlsPowerJac_le hz Q
  exact IntegrableOn.mono_set hh (fun _ hz => hz.1.1)


variable [InnerProductSpace ℝ E] {g : ℂ → E} {D : ℂ → ℂ →L[ℝ] E}

theorem DLSBallGradient.integrable_density (hg : DLSBallGradient g D) :
    IntegrableOn (fun z => dlsPlaneDensity (D z)) 𝔻 := by
  have h (v : ℂ) := (memLp_two_iff_integrable_sq_norm
    (hg.2.1 v).aestronglyMeasurable).mp (hg.2.1 v)
  exact (h 1).add (h Complex.I)

theorem DLSBallGradient.descend_density (hg : DLSBallGradient g D) (i : Fin Q) :
    IntegrableOn (fun z => dlsPlaneDensity (dlsDescend i D z)) 𝔻 := by
  simp only [dlsDescend,dlsPlaneDensity_root]
  exact (dlsRootBranch_integral hg.integrable_density i).1

theorem DLSBallGradient.descend_memLp (hg : DLSBallGradient g D) (i : Fin Q) (v : ℂ) :
    MemLp (fun z => dlsDescend i D z v) 2 μ := by
  let w (x : ℂ) := v * ((Q:ℂ) * dlsRootBranch i x ^ (Q-1))⁻¹
  have hw : Measurable w := by
    have hu := dlsRootBranch_measurable i
    unfold w
    fun_prop
  have he : (fun x => dlsDescend i D x v) = fun x =>
      (w x).re • D (dlsRootBranch i x) 1 + (w x).im • D (dlsRootBranch i x) Complex.I := by
    funext x
    change D (dlsRootBranch i x) (w x) = _
    rw [← map_smul,← map_smul,← map_add]
    simp only [Complex.real_smul,mul_one,Complex.re_add_im]
  have hm : AEStronglyMeasurable (fun x => dlsDescend i D x v) μ := by
    rw [he]
    have h (a : ℂ) := (hg.2.1 a).aestronglyMeasurable.comp_quasiMeasurePreserving
      (dlsRootBranch_quasiMeasurePreserving i)
    exact ((Complex.measurable_re.comp hw).aestronglyMeasurable.smul (h 1)).add
      ((Complex.measurable_im.comp hw).aestronglyMeasurable.smul (h Complex.I))
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hI : Integrable (fun z => dlsPlaneDensity (dlsDescend i D z)) μ := hg.descend_density i
  refine (hI.const_mul (‖v‖^2)).mono' (hm.norm.pow 2) (.of_forall ?_)
  intro z
  rw [Real.norm_of_nonneg (sq_nonneg _),← dlsPlaneDensity_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The conformal energy ratio for a weak gradient upstairs. -/
theorem DLSBallGradient.descend_energy
    (hg : DLSBallGradient (fun z : ℂ => g (z^Q)) D) (i : Fin Q) :
    (∫ z in 𝔻, dlsPlaneDensity (D z)) =
      Q * ∫ x in 𝔻, dlsPlaneDensity (dlsDescend i D x) := by
  have h := dlsPowerJac_integral (Nat.zero_lt_of_lt i.isLt) (hg.descend_density i)
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hg.descend_pullback i] with z hz
  unfold dlsPlaneDensity
  rw [← hz 1,← hz Complex.I]
  change ‖dlsDescend i D (z^Q) (1 * ((Q:ℂ) * z^(Q-1)))‖^2 +
    ‖dlsDescend i D (z^Q) (Complex.I * ((Q:ℂ) * z^(Q-1)))‖^2 = _
  rw [one_mul,dlsPlaneDensity_mul]
  rfl

end LeanGeometry.QValued
