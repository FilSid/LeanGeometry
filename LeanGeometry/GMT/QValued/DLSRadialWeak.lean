module

public import LeanGeometry.GMT.QValued.DLSRadialMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak derivatives of the zero-homogeneous extension

The tangential integration by parts identity and the ordinary fundamental
theorem of calculus on rays cancel the curvature term. The factor t^(m−1)
kills the inner endpoint at the origin whenever m ≥ 2.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m : ℕ}
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
variable {x : Source m} {a R : ℝ} {Ω : Set (Source m)} {φ : Source m → ℝ}
variable {j : Fin m}

private def rayTerm (x : X) (φ : X → ℝ) (j : Fin m) (t : ℝ) (θ : S) : ℝ :=
  θ.val j * (((m : ℝ) - 1) * t^(m-2) * φ (x + t • θ.val) +
    t^(m-1) * fderiv ℝ φ (x + t • θ.val) θ.val)

private theorem rayTerm_continuous (x : X) (hφ : ContDiff ℝ ∞ φ) (j : Fin m) :
    Continuous (fun z : ℝ × S => rayTerm x φ j z.1 z.2) := by
  have hf := hφ.continuous_fderiv (by simp)
  have hc := hφ.continuous
  unfold rayTerm
  fun_prop

private theorem int_sphere_mul {f g : S → ℝ} (hf : Integrable f σ) (hg : Continuous g) :
    Integrable (fun θ => f θ * g θ) σ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact hf.mul_bdd hg.aestronglyMeasurable (.of_forall fun θ => hC θ (mem_univ _))

set_option maxHeartbeats 600000 in
private theorem int_sphere_at_radius (hm : 2 ≤ m) (x : X) {t : ℝ} (ht : 0 < t)
    {u g : S → ℝ} (hu : Integrable u σ) (hg : Integrable g σ)
    (hd : IsWeakSpherePartial u g j) (hφ : ContDiff ℝ ∞ φ) :
    t^(m-1) * (∫ θ : S, t⁻¹ * g θ * φ (x + t • θ.val) +
      u θ * fderiv ℝ φ (x + t • θ.val) (EuclideanSpace.single j 1) ∂σ) =
    ∫ θ : S, u θ * rayTerm x φ j t θ ∂σ := by
  have hf := hφ.continuous_fderiv (by simp)
  have hc := hφ.continuous
  let ψ : X → ℝ := fun y => φ (x + t • y)
  have hψ : ContDiff ℝ ∞ ψ := by unfold ψ; fun_prop
  have hdψ (θ : S) : fderiv ℝ ψ θ.val (dlsSphereVector j θ) =
      t * (fderiv ℝ φ (x + t • θ.val) (EuclideanSpace.single j 1) -
        θ.val j * fderiv ℝ φ (x + t • θ.val) θ.val) := by
    have h₁ := ((hasFDerivAt_id (𝕜 := ℝ) θ.val).const_smul t).const_add x
    have h₂ := ((hφ.differentiable (by simp)) (x + t • θ.val)).hasFDerivAt.comp θ.val h₁
    rw [show fderiv ℝ ψ θ.val = _ from h₂.fderiv]
    simp [dlsSphereVector,map_sub,map_smul]
    ring
  have he : (∫ θ : S, t⁻¹ * g θ * φ (x + t • θ.val) ∂σ) =
      t⁻¹ * ∫ θ : S, g θ * ψ θ.val ∂σ := by
    simp only [ψ, ← integral_const_mul, mul_assoc]
  have hi₁ : Integrable (fun θ : S => t⁻¹ * g θ * φ (x + t • θ.val)) σ :=
    int_sphere_mul (hg.const_mul _) (by fun_prop)
  have hi₂ : Integrable (fun θ : S =>
      u θ * fderiv ℝ φ (x + t • θ.val) (EuclideanSpace.single j 1)) σ :=
    int_sphere_mul hu (by fun_prop)
  have hi₃ : Integrable (fun θ : S => u θ * (((m:ℝ)-1)*θ.val j*ψ θ.val -
      fderiv ℝ ψ θ.val (dlsSphereVector j θ))) σ := by
    apply int_sphere_mul hu
    simp_rw [hdψ]
    have hc' := hψ.continuous
    fun_prop
  rw [integral_add hi₁ hi₂, he, hd ψ hψ, ← integral_const_mul,
    ← integral_add (hi₃.const_mul _) hi₂, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun θ => ?_
  dsimp only
  rw [hdψ]
  dsimp only [rayTerm, ψ]
  rw [show t^(m-1) = t^(m-2)*t by rw [← pow_succ,show m-2+1 = m-1 by omega]]
  field_simp
  ring



private theorem rayTerm_integral_zero (hm : 2 ≤ m) (h : IsDLSShell x a R Ω)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (j : Fin m) (θ : S) :
    (∫ t in Ioo a R, rayTerm x φ j t θ) = 0 := by
  let f : ℝ → ℝ := fun t => θ.val j * (t^(m-1) * φ (x + t • θ.val))
  have hd (t : ℝ) : HasDerivAt f (rayTerm x φ j t θ) t := by
    have hr := ((hasDerivAt_id' t).smul_const θ.val).const_add x
    have hφt := ((hφ.differentiable (by simp)) (x + t • θ.val)).hasFDerivAt.comp_hasDerivAt t hr
    have hder := (((hasDerivAt_id' t).pow (m-1)).mul hφt).const_mul (θ.val j)
    simpa only [rayTerm,f,Pi.pow_apply, Nat.cast_sub (show 1 ≤ m by omega),
      Nat.cast_one, one_smul, mul_one, show m-1-1 = m-2 by omega] using! hder
  have hi : Continuous (fun t => rayTerm x φ j t θ) :=
    (rayTerm_continuous x hφ j).comp (continuous_id.prodMk continuous_const)
  have hR := h.nonneg.trans_lt h.lt
  have heR : φ (x + R • θ.val) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx =>
      lt_irrefl R (((h.polar hR θ).mp (hs hx)).2)
  have hea : f a = 0 := by
    rcases h.nonneg.eq_or_lt with rfl | ha
    · simp [f, zero_pow (show m-1 ≠ 0 by omega)]
    · have he : φ (x + a • θ.val) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hx =>
          lt_irrefl a (((h.polar ha θ).mp (hs hx)).1)
      simp [f, he]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.lt.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.intervalIntegrable _ _), hea]
  simp [f, heR]

private theorem rayTerm_fubini (hm : 2 ≤ m) (h : IsDLSShell x a R Ω)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (j : Fin m) {u : S → ℝ}
    (hu : Integrable u σ) :
    (∫ t in Ioo a R, ∫ θ : S, u θ * rayTerm x φ j t θ ∂σ) = 0 := by
  have hc := rayTerm_continuous x hφ j
  have hi : Integrable (fun z : ℝ × S => u z.2)
      ((volume.restrict (Ioo a R)).prod σ) := by
    simpa only [one_mul] using
      (integrable_const (μ := volume.restrict (Ioo a R)) (1:ℝ)).mul_prod hu
  have hprod : Integrable (Function.uncurry fun t θ => u θ * rayTerm x φ j t θ)
      ((volume.restrict (Ioo a R)).prod σ) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := R) |>.prod (show IsCompact (univ : Set S) from isCompact_univ))
      |>.exists_bound_of_continuousOn hc.continuousOn
    refine hi.mul_bdd (c := C) hc.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with z hz using hC z ⟨Ioo_subset_Icc_self hz,mem_univ _⟩
  rw [integral_integral_swap hprod]
  simp_rw [integral_const_mul, rayTerm_integral_zero hm h hφ hs j, mul_zero, integral_zero]


variable [NeZero m]

/-- A zero-homogeneous extension differentiates by dividing the weak angular
derivative by the distance to the center. This holds also across the center. -/
theorem IsWeakSpherePartial.radial (hm : 2 ≤ m) (h : IsDLSShell x a R Ω)
    {u g : S → ℝ} (hd : IsWeakSpherePartial u g j) (hu : Integrable u σ) (hg : Integrable g σ) :
    IsWeakPartial Ω (fun y => u (dlsDirection x y))
      (fun y => (dist y x)⁻¹ * g (dlsDirection x y)) j := by
  intro φ hφ hc hs
  have hu' : IntegrableOn (fun y => u (dlsDirection x y)) Ω := by
    simpa only [one_mul] using h.integrable_product (w := fun _ => 1)
      ((show Continuous fun t : ℝ => t^(m-1) * 1 by fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) hu
  have hg' : IntegrableOn (fun y => (dist y x)⁻¹ * g (dlsDirection x y)) Ω := by
    apply h.integrable_product (w := fun t => t⁻¹) _ hg
    refine (((show Continuous fun t : ℝ => t^(m-2) by fun_prop).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self).congr_fun (fun t ht => ?_) measurableSet_Ioo
    have ht0 := h.nonneg.trans_lt ht.1
    rw [show t^(m-1) = t^(m-2)*t by rw [← pow_succ,show m-2+1 = m-1 by omega]]
    field_simp
  have h₁ : IntegrableOn (fun y => (dist y x)⁻¹ * g (dlsDirection x y) * φ y) Ω := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    exact Integrable.mul_bdd hg' hφ.continuous.aestronglyMeasurable
      ((ae_restrict_mem h.isOpen.measurableSet).mono fun y hy =>
        hC y (ball_subset_closedBall (h.subset hy)))
  have h₂ : IntegrableOn (fun y => u (dlsDirection x y) *
      fderiv ℝ φ y (EuclideanSpace.single j 1)) Ω := by
    have hf := (hφ.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := (EuclideanSpace.single j 1 : X)))
    obtain ⟨C,hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.mul_bdd hu' hf.aestronglyMeasurable
      ((ae_restrict_mem h.isOpen.measurableSet).mono fun y hy =>
        hC y (ball_subset_closedBall (h.subset hy)))
  rw [← add_eq_zero_iff_eq_neg, ← integral_add h₁ h₂]
  refine (h.integral_spheres (h₁.add h₂)).trans ?_
  rw [ ← rayTerm_fubini hm h hφ hs j hu]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 := h.nonneg.trans_lt ht.1
  simp only [Pi.add_apply,dls_direction_polar x ht0,dls_dist_polar x ht0.le]
  exact int_sphere_at_radius hm x ht0 hu hg hd hφ

end LeanGeometry.QValued
