module

public import LeanGeometry.GMT.QValued.DLSSliceField
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # A weak identity on almost every sphere

Apply the scalar weak derivative to a smooth multiple of a tangential
field. Radial cutoffs introduce no derivative term because the field
is orthogonal to the radial direction.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace ENNReal

variable {m : ℕ} {x : Source m} {r R : ℝ}
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

variable {u : Source m → ℝ} {G : Source m → Source m} {φ : Source m → ℝ}
local notation "U" => ball x R
local notation "μ" => volume.restrict (ball x R)

/-- The sum of the two sides of tangential integration by parts,
in ambient coordinates. -/
@[expose] def dlsSliceForm (x : X) (j : Fin m) (u : X → ℝ) (G : X → X)
    (φ : X → ℝ) (y : X) : ℝ :=
  ⟪G y,dlsSliceField x j y⟫ * φ y +
    u y * (fderiv ℝ φ y (dlsSliceField x j y) - ((m:ℝ)-1) * (y-x) j * φ y)

private theorem coord_smooth (x : X) (j k : Fin m) :
    ContDiff ℝ ∞ (fun y => dlsSliceField x j y k) :=
  (EuclideanSpace.proj k : X →L[ℝ] ℝ).contDiff.comp (dlsSliceField_smooth x j)

private theorem sum_form (u : X → ℝ) (G : X → X) (x y : X)
    (j : Fin m) (hφ : ContDiff ℝ ∞ φ) :
    (∑ k, (G y k * (dlsSliceField x j y k * φ y) +
      u y * fderiv ℝ (fun t => dlsSliceField x j t k * φ t) y (e k))) =
      dlsSliceForm x j u G φ y := by
  have he (k : Fin m) :
      fderiv ℝ (fun t => dlsSliceField x j t k * φ t) y (e k) =
        dlsSliceField x j y k * fderiv ℝ φ y (e k) +
        φ y * fderiv ℝ (fun t => dlsSliceField x j t k) y (e k) := by
    rw [fderiv_fun_mul ((coord_smooth x j k).differentiable (by simp) y)
      (hφ.differentiable (by simp) y)]
    rfl
  have hG : ∑ k, G y k * dlsSliceField x j y k = ⟪G y,dlsSliceField x j y⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    dls_sum_coord_apply,← Finset.mul_sum,dlsSliceField_div]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,hG,dlsSliceForm]
  ring

private theorem int_mul_ball {g w : Source m → ℝ} (hg : Integrable g μ) (hw : Continuous w) :
    Integrable (fun y => g y * w y) μ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hw.continuousOn
  exact hg.mul_bdd hw.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_ball).mono fun _ hy => hC _ (ball_subset_closedBall hy))

private theorem integrable_form (hu : Integrable u μ) (hG : Integrable G μ)
    (j : Fin m) (hφ : ContDiff ℝ ∞ φ) :
    Integrable (dlsSliceForm x j u G φ) μ := by
  have hf := (dlsSliceField_smooth x j).continuous
  have hi : Integrable (fun y => ⟪G y,dlsSliceField x j y⟫) μ := by
    apply (int_mul_ball hG.norm hf.norm).mono' (hG.aestronglyMeasurable.inner
      hf.aestronglyMeasurable)
    exact Eventually.of_forall fun _ => norm_inner_le_norm _ _
  have hc : Continuous (fun y : X => (y-x) j) :=
    (EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp (continuous_id.sub continuous_const)
  exact (int_mul_ball hi hφ.continuous).add (int_mul_ball hu
    (((hφ.continuous_fderiv (by simp)).clm_apply hf).sub
      ((continuous_const.mul hc).mul hφ.continuous)))

private theorem form_zero (hu : Integrable u μ) (hG : Integrable G μ)
    (hd : ∀ k, IsWeakPartial U u (fun y => G y k) k)
    (j : Fin m) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ U) :
    (∫ y in U, dlsSliceForm x j u G φ y) = 0 := by
  let ψ (k : Fin m) (t : X) := dlsSliceField x j t k * φ t
  let B (k : Fin m) (y : X) := G y k * ψ k y + u y * fderiv ℝ (ψ k) y (e k)
  have h (k : Fin m) : Integrable (B k) μ ∧ (∫ y, B k y ∂μ) = 0 := by
    have hp : ContDiff ℝ ∞ (ψ k) := (coord_smooth x j k).mul hφ
    have hsub : tsupport (ψ k) ⊆ U :=
      (tsupport_mul_subset_right (f := fun t => dlsSliceField x j t k) (g := φ)).trans hs
    have hK : HasCompactSupport (ψ k) :=
      (isCompact_closedBall x R).of_isClosed_subset (isClosed_tsupport _) (hsub.trans ball_subset_closedBall)
    have ha := int_mul_ball (memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hG).eval_piLp k))
      hp.continuous
    have hb := int_mul_ball hu ((hp.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := e k)))
    refine ⟨ha.add hb,?_⟩
    change (∫ y, G y k * ψ k y + u y * fderiv ℝ (ψ k) y (e k) ∂μ) = 0
    rw [integral_add (show Integrable (fun y => G y k * ψ k y) μ from ha) hb,
      hd k _ hp hK hsub,neg_add_cancel]
  have he : dlsSliceForm x j u G φ = fun y => ∑ k, B k y :=
    funext fun y => (sum_form u G x y j hφ).symm
  rw [he,integral_finsetSum _ (fun k _ => (h k).1)]
  exact Finset.sum_eq_zero fun k _ => (h k).2


private theorem slice_radial_zero [NeZero m] {g : Source m → ℝ} (hg : Integrable g μ)
    (ht : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo 0 R →
      (∫ y in U, η (dist y x) * g y) = 0) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), (∫ θ : S, g (x + r • (θ:X)) ∂σ) = 0 := by
  suffices h : ∀ᵐ r, r ∈ Ioo 0 R → dlsSurfaceIntegral x r g = 0 by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h] with r hr hu
    exact (mul_eq_zero.mp (hr hu)).resolve_left (pow_pos hu.1 _).ne'
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (dls_integrable_spheres hg).2.locallyIntegrableOn ?_
  intro η hη hc hs
  have h := ht η hη hs
  have hi := int_mul_ball hg (hη.continuous.comp (continuous_id.dist (continuous_const (y := x))))
  have hi' : IntegrableOn (fun y => η (dist y x) * g y) U :=
    hi.congr (.of_forall fun _ => mul_comm _ _)
  rw [dls_integral_ball_spheres hi'] at h
  have hh : (∫ s in Ioo 0 R, η s • dlsSurfaceIntegral x s g) =
      ∫ s, η s • dlsSurfaceIntegral x s g :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s h => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs s) h),zero_smul]
  rw [← hh]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo ?_) h
  intro s hu
  simp only [dlsSurfaceIntegral,smul_eq_mul,dls_dist_polar x hu.1.le,integral_const_mul]
  ring

/-- For each fixed smooth ambient test, the integrated tangential
form vanishes on almost every sphere. -/
theorem dls_ae_slice_form [NeZero m] (hu : Integrable u μ) (hG : Integrable G μ)
    (hd : ∀ k, IsWeakPartial U u (fun y => G y k) k)
    (j : Fin m) (hφ : ContDiff ℝ ∞ φ) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      (∫ θ : S, dlsSliceForm x j u G φ (x + r • (θ:X)) ∂σ) = 0 := by
  apply slice_radial_zero (integrable_form hu hG j hφ)
  intro η hη hs
  have h0 : η =ᶠ[𝓝 0] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => (lt_irrefl _) (hs h).1)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), η t = η 0 :=
    h0.mono fun _ h => h.trans h0.eq_of_nhds.symm
  let ψ := fun y => η (dist y x)
  have hp : ContDiff ℝ ∞ ψ := dls_contDiff_radial x hη he
  have hsub : tsupport (ψ * φ) ⊆ U := by
    apply tsupport_mul_subset_left.trans
    apply (closure_minimal (t := (fun y => dist y x) ⁻¹' tsupport η) ?_
      ((isClosed_tsupport _).preimage (by fun_prop))).trans
    · exact fun _ h => mem_ball.mpr (hs h).2
    · exact fun _ h => subset_closure h
  refine Eq.trans (integral_congr_ae ?_) (form_zero hu hG hd j (hp.mul hφ) hsub)
  filter_upwards with y
  have hzero : fderiv ℝ ψ y (dlsSliceField x j y) = 0 := by
    rw [dls_fderiv_radial x y _ (hη.of_le (by simp)) he,dlsSliceField_orthogonal,mul_zero]
  simp only [dlsSliceForm,fderiv_fun_mul (hp.differentiable (by simp) y)
    (hφ.differentiable (by simp) y),add_apply,smul_apply,hzero,smul_eq_mul]
  unfold ψ
  ring

end LeanGeometry.QValued
