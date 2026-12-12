module

public import LeanGeometry.GMT.QValued.DLSHomogeneityWeak
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Dilation of compact scalar test functions -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "B" => ball x R
local notation "μB" => volume.restrict B

variable {u ψ : Source m → ℝ}
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

variable {t : ℝ}

private theorem dilated_support (hs : tsupport ψ ⊆ B) (ht : 1 ≤ t) :
    tsupport (fun y => ψ (x + t • (y-x))) ⊆ B := by
  let p (y : X) := x + t • (y-x)
  intro y hy
  have h := mem_ball.mp (hs (tsupport_comp_subset_preimage ψ
    (show Continuous p from by unfold p; fun_prop) hy))
  change dist (x + t • (y-x)) x < R at h
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
    (zero_le_one.trans ht)] at h
  exact mem_ball.mpr ((dist_eq_norm _ _).trans_lt
    ((le_mul_of_one_le_left (norm_nonneg _) ht).trans_lt h))

private theorem dilation_deriv (hu : Integrable u μB)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, u y * ψ (x + s • (y-x)) ∂μB)
      (∫ y, u y * fderiv ℝ ψ (x + t • (y-x)) (y-x) ∂μB) t := by
  let p (s : ℝ) (y : X) := x + s • (y-x)
  let F (s : ℝ) (y : X) := u y * ψ (p s y)
  let G (s : ℝ) (y : X) := u y * fderiv ℝ ψ (p s y) (y-x)
  have cp (s) : Continuous (p s) := by unfold p; fun_prop
  have cp' (y : X) (s : ℝ) : HasDerivAt (fun t => p t y) (y-x) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (y-x)).const_add x
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hi (s : ℝ) : Integrable (F s) μB :=
    hu.mul_bdd (hψ.continuous.comp (cp s)).aestronglyMeasurable
      (Eventually.of_forall fun y => hC _)
  have hc' := hψ.continuous_fderiv (by simp)
  obtain ⟨K,hK⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hc'
  have hK' : 0 ≤ K := (norm_nonneg _).trans (hK x)
  have hm : AEStronglyMeasurable (G t) μB := hu.aestronglyMeasurable.mul
    (((hc'.comp (cp t)).clm_apply (continuous_id.sub continuous_const)).aestronglyMeasurable)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μB) (F := F) (F' := G)
    univ_mem (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t) hm ?_
      (hu.norm.mul_const (K * R)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy s _
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ ψ (p s y)).le_opNorm (y-x)).trans
      (mul_le_mul (hK _) ((dist_eq_norm y x).symm.trans_le (mem_ball.mp hy).le)
        (norm_nonneg _) hK')) (norm_nonneg _)
  · filter_upwards with y s _
    exact (((hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (cp' y s)).const_mul (u y))

/-- The weak Euler identity gives an exact dilation law in duality
with all smooth tests. The proof differentiates the test, never the
potentially nonsmooth map along a prescribed ray. -/
theorem dls_euler_test_dilation (hu : Integrable u μB)
    (he : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ y, u y * fderiv ℝ ψ y (y-x) ∂μB) = -((m:ℝ) + α) * ∫ y, u y * ψ y ∂μB)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ B)
    (ht : 1 ≤ t) :
    t ^ ((m:ℝ) + α) * (∫ y, u y * ψ (x + t • (y-x)) ∂μB) =
      ∫ y, u y * ψ y ∂μB := by
  let β : ℝ := m + α
  let F (s : ℝ) := ∫ y, u y * ψ (x + s • (y-x)) ∂μB
  let H (s : ℝ) := s ^ β * F s
  have hd (s : ℝ) (hs' : 1 ≤ s) : HasDerivAt H 0 s := by
    let p (y : X) := x + s • (y-x)
    have hsp := dilated_support hs hs'
    have hp : HasCompactSupport (ψ ∘ p) :=
      (isCompact_closedBall x R).of_isClosed_subset (isClosed_tsupport _)
        (hsp.trans ball_subset_closedBall)
    have cp : ContDiff ℝ ∞ p := by unfold p; fun_prop
    have hf := he _ (hψ.comp cp) hp hsp
    have hper (y : X) : fderiv ℝ (ψ ∘ p) y (y-x) = s * fderiv ℝ ψ (p y) (y-x) := by
      have h : HasFDerivAt p (s • ContinuousLinearMap.id ℝ X) y :=
        (((hasFDerivAt_id y).sub_const x).const_smul s).const_add x
      rw [((hψ.differentiable (by simp) _).hasFDerivAt.comp y h).fderiv]
      simp
    simp_rw [hper,show ∀ a b : ℝ, a * (s * b) = s * (a * b) from fun a b => mul_left_comm a s b,
      integral_const_mul] at hf
    have hs₀ : 0 < s := zero_lt_one.trans_le hs'
    have h := ((hasDerivAt_id' s).rpow_const (p := β) (Or.inl hs₀.ne')).mul
      (dilation_deriv hu hψ hc s)
    change s * (∫ y, u y * fderiv ℝ ψ (x + s • (y-x)) (y-x) ∂μB) = -β * F s at hf
    convert h using 1
    rw [Real.rpow_sub_one hs₀.ne']
    field_simp
    unfold F at *
    linear_combination -s ^ β * hf
  have h := constant_of_has_deriv_right_zero
    (show ContinuousOn H (Icc 1 t) from fun s hs =>
      (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
  simpa only [H,F,β,Real.one_rpow,one_mul,one_smul,add_sub_cancel] using h

end LeanGeometry.QValued
