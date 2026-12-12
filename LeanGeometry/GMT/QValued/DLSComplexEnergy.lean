module

public import LeanGeometry.GMT.QValued.DLSComplexJacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Branchwise conformal energy

DLS, Lemma 3.12, (3.26). The following integral identity holds for any
real differential field on the disk with integrable squared norm. We also
identify the integrand with the derivatives of the inverse branches for
a.e. differentiable representatives. The weak Sobolev gluing across the
cut is a separate question.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric

local notation "𝔻" => (ball (0:ℂ) 1)

variable {Q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dls_ae_slitPlane : ∀ᵐ z : ℂ, z ∈ Complex.slitPlane := by
  have hker : LinearMap.ker Complex.imLm ≠ ⊤ := by
    intro h
    have hi : Complex.I ∈ LinearMap.ker Complex.imLm := h.symm ▸ Submodule.mem_top
    simpa using (show Complex.I.im = 0 from hi)
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hker)
  intro z hz
  exact not_not.mp (fun hn => hz (Complex.mem_slitPlane_iff.mpr (.inr hn)))

theorem dlsRootBranch_quasiMeasurePreserving (i : Fin Q) :
    QuasiMeasurePreserving (dlsRootBranch i) (volume.restrict 𝔻) (volume.restrict 𝔻) := by
  refine ⟨(dlsRootBranch_measurable i).aemeasurable,?_⟩
  apply Measure.AbsolutelyContinuous.mk
  intro s hs he
  rw [Measure.restrict_apply hs] at he
  rw [Measure.map_apply (dlsRootBranch_measurable i) hs,
    Measure.restrict_apply ((dlsRootBranch_measurable i) hs)]
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (f := fun z : ℂ => z^Q) (fun z _ =>
      (dlsPower_hasFDerivAt Q z).differentiableAt.differentiableWithinAt) he)
  exact fun x hx => ⟨_,⟨hx.1,dlsRootBranch_mem_disk i hx.2⟩,dlsRootBranch_pow i x⟩

/-- Complex derivative of a root branch away from the branch cut. -/
theorem dlsRootBranch_hasDerivAt (i : Fin Q) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (dlsRootBranch i) ((Q:ℂ) * dlsRootBranch i x ^ (Q-1))⁻¹ x := by
  have hd : DifferentiableAt ℂ (dlsRootBranch i) x := by
    unfold dlsRootBranch dlsRootOrbit
    exact (differentiableAt_id.cpow_const hx).mul_const _
  have he : dlsRootBranch i ^ Q = id := funext (dlsRootBranch_pow i)
  have h := hd.hasDerivAt.pow Q
  rw [he] at h
  have h' := h.unique (hasDerivAt_id x)
  rw [inv_eq_of_mul_eq_one_right h']
  exact hd.hasDerivAt

/-- Squared Hilbert–Schmidt norm in the complex coordinate frame 1, i. -/
@[expose] def dlsPlaneDensity (A : ℂ →L[ℝ] E) : ℝ := ‖A 1‖^2 + ‖A Complex.I‖^2

/-- Precomposition with complex multiplication scales energy by the
squared modulus. This is a pointwise statement for real-linear maps. -/
theorem dlsPlaneDensity_mul (A : ℂ →L[ℝ] E) (w : ℂ) :
    ‖A w‖^2 + ‖A (Complex.I * w)‖^2 = ‖w‖^2 * dlsPlaneDensity A := by
  have he : w.re • (1:ℂ) + w.im • Complex.I = w := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im w
  have he' : w.re • Complex.I - w.im • (1:ℂ) = Complex.I * w := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have ha : A w = w.re • A 1 + w.im • A Complex.I := by
    rw [← A.map_smul,← A.map_smul,← A.map_add,he]
  have hb : A (Complex.I * w) = w.re • A Complex.I - w.im • A 1 := by
    rw [← A.map_smul,← A.map_smul,← A.map_sub,he']
  rw [ha,hb,norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (A Complex.I) (A 1),
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,dlsPlaneDensity]
  ring



/-- Inverse differential in a given root branch, set to zero when its
denominator vanishes. -/
@[expose] def dlsRootDifferential (i : Fin Q) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ
    ((Q:ℂ) * dlsRootBranch i x ^ (Q-1))⁻¹).restrictScalars ℝ

theorem dlsPlaneDensity_root (A : ℂ →L[ℝ] E) (i : Fin Q) (x : ℂ) :
    dlsPlaneDensity (A.comp (dlsRootDifferential i x)) =
      (‖(Q:ℂ) * dlsRootBranch i x ^ (Q-1)‖^2)⁻¹ * dlsPlaneDensity A := by
  let w := ((Q:ℂ) * dlsRootBranch i x ^ (Q-1))⁻¹
  change ‖A (1 * w)‖^2 + ‖A (Complex.I * w)‖^2 = _
  rw [one_mul,dlsPlaneDensity_mul]
  unfold w
  rw [norm_inv,inv_pow]

/-- The integral in DLS (3.26) for a field of real-linear differentials,
with the pullback differential on every root branch. -/
theorem dlsRootDifferential_energy (hQ : 0 < Q) (A : ℂ → ℂ →L[ℝ] E)
    (hi : IntegrableOn (fun z => dlsPlaneDensity (A z)) 𝔻) :
    (∫ x in 𝔻, ∑ i : Fin Q,
      dlsPlaneDensity ((A (dlsRootBranch i x)).comp (dlsRootDifferential i x))) =
      ∫ z in 𝔻, dlsPlaneDensity (A z) := by
  simp only [dlsPlaneDensity_root]
  exact dlsRootBranch_integral_sum hQ hi

/-- Branchwise conformal invariance (3.26) for a.e. differentiable
representatives with square-integrable differential. The values of the
derivatives on the cut and at the origin do not affect the identity. -/
theorem dls_complex_branch_energy (hQ : 0 < Q) (ζ : ℂ → E)
    (hd : ∀ᵐ z ∂volume.restrict 𝔻, DifferentiableAt ℝ ζ z)
    (hi : IntegrableOn (fun z => dlsPlaneDensity (fderiv ℝ ζ z)) 𝔻) :
    (∫ x in 𝔻, ∑ i : Fin Q, dlsPlaneDensity (fderiv ℝ (ζ ∘ dlsRootBranch i) x)) =
      ∫ z in 𝔻, dlsPlaneDensity (fderiv ℝ ζ z) := by
  refine Eq.trans ?_ (dlsRootDifferential_energy hQ (fderiv ℝ ζ) hi)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae dls_ae_slitPlane,
    ae_all_iff.mpr fun i : Fin Q => (dlsRootBranch_quasiMeasurePreserving i).ae hd]
    with x hx hdx
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : HasFDerivAt (dlsRootBranch i) (dlsRootDifferential i x) x :=
    (dlsRootBranch_hasDerivAt i hx).hasFDerivAt.restrictScalars ℝ
  rw [((hdx i).hasFDerivAt.comp x hb).fderiv]

end LeanGeometry.QValued
