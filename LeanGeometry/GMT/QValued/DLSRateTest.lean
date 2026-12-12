module

public import LeanGeometry.GMT.QValued.DLSRateDefect
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Testing the radial error against a dilated function -/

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

variable {u v ψ : Source m → ℝ}
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

private theorem radial_test_int (hu : Integrable u μΩ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun y => u y * ψ y) μΩ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hψ
  exact hu.mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hC)

/-- Integration by parts against the vector field (y-x) ψ(y). -/
theorem dls_defect_weak_test (hb : IsBounded (Ω : Set X))
    (hu : MemLp u 2 μΩ) {G : Fin m → X → ℝ} (hG : ∀ j, MemLp (G j) 2 μΩ)
    (hd : ∀ j, IsWeakPartial Ω u (G j) j)
    (hv : Integrable v μΩ) (he : ∀ y, v y = (∑ j, (y-x) j * G j y) - α * u y)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (Ω : Set X)) :
    (∫ y, u y * fderiv ℝ ψ y (y-x) ∂μΩ) = -((m:ℝ) + α) * (∫ y, u y * ψ y ∂μΩ) -
      ∫ y, v y * ψ y ∂μΩ := by
  let : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi := hu.integrable (by norm_num)
  let φ (j : Fin m) : X → ℝ := (fun y => (y-x) j) * ψ
  have hφ (j : Fin m) : ContDiff ℝ ∞ (φ j) := by
    apply ContDiff.mul _ hψ
    exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) j).contDiff.comp
      (contDiff_id.sub contDiff_const)
  have hs' (j : Fin m) : tsupport (φ j) ⊆ (Ω : Set X) := by
    apply Subset.trans _ hs
    apply closure_mono
    exact fun y hy => fun hh => hy (by simp [φ,show ψ y = 0 from hh])
  have hf (j : Fin m) : HasCompactSupport (φ j) := hc.mul_left
  have h₁ (j : Fin m) : Integrable (fun y => G j y * φ j y) μΩ :=
    radial_test_int ((hG j).integrable (by norm_num)) (hφ j).continuous (hf j)
  have h₂ (j : Fin m) : Integrable (fun y => u y * fderiv ℝ (φ j) y (e j)) μΩ := by
    obtain ⟨C,hC⟩ := ((hf j).fderiv ℝ).exists_bound_of_continuous
      ((hφ j).continuous_fderiv (by simp))
    exact hi.mul_bdd (((hφ j).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable (Eventually.of_forall fun y =>
        ((fderiv ℝ (φ j) y).le_opNorm (e j)).trans
          (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)))
  have hsum : (∫ y, ∑ j, (G j y * φ j y + u y * fderiv ℝ (φ j) y (e j)) ∂μΩ) = 0 := by
    rw [integral_finsetSum _]
    swap
    · exact fun j _ => (h₁ j).add (h₂ j)
    apply Finset.sum_eq_zero
    intro j _
    rw [integral_add (h₁ j) (h₂ j),hd j _ (hφ j) (hf j) (hs' j),neg_add_cancel]
  have hD (j : Fin m) (y : X) :
      fderiv ℝ (φ j) y (e j) = ψ y + (y-x) j * fderiv ℝ ψ y (e j) := by
    let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) j
    have h : HasFDerivAt (fun y => (y-x) j) P y := by
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using!
        P.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
    unfold φ
    rw [fderiv_mul h.differentiableAt (hψ.differentiable (by simp) y),h.fderiv]
    simp [P,add_comm]
  let z (y : X) := ((m:ℝ) + α) * (u y * ψ y) + v y * ψ y
  let w (y : X) := u y * fderiv ℝ ψ y (y-x)
  have hh : (fun y => ∑ j, (G j y * φ j y + u y * fderiv ℝ (φ j) y (e j))) =ᵐ[μΩ]
      fun y => z y + w y := by
    filter_upwards with y
    have hy := sub_eq_iff_eq_add.mp (he y).symm
    have hb' : (∑ j, (y-x) j • e j) = y-x := by
      simpa using (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (y-x)
    have hψ' : (∑ j, (y-x) j * fderiv ℝ ψ y (e j)) = fderiv ℝ ψ y (y-x) := by
      simp_rw [← smul_eq_mul,← map_smul,← map_sum,hb']
    have hφ' (j : Fin m) : G j y * φ j y = ((y-x) j * G j y) * ψ y := by
      simp only [φ,Pi.mul_apply]
      ring
    simp_rw [hD,hφ',Finset.sum_add_distrib,← Finset.sum_mul,hy,← Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hψ']
    unfold z w
    ring
  have hz : Integrable z μΩ :=
    ((radial_test_int hi hψ.continuous hc).const_mul _).add (radial_test_int hv hψ.continuous hc)
  have hw : Integrable w μΩ := ((integrable_finsetSum _ fun j _ =>
    (h₁ j).add (h₂ j)).congr hh).sub hz |>.congr (Eventually.of_forall fun y => add_sub_cancel_left _ _)
  rw [integral_congr_ae hh,integral_add hz hw] at hsum
  unfold z w at hsum
  rw [integral_add ((radial_test_int hi hψ.continuous hc).const_mul _)
    (radial_test_int hv hψ.continuous hc),integral_const_mul] at hsum
  linarith

variable {t : ℝ}
local notation "𝔹" => ball (0:X) 1

private theorem dilated_support (hs : tsupport ψ ⊆ 𝔹) (hr : 0 < r) :
    tsupport (fun y => ψ (r⁻¹ • (y-x))) ⊆ ball x r := by
  intro y hy
  have h := mem_ball_zero_iff.mp (hs (tsupport_comp_subset_preimage ψ
    (show Continuous (fun y => r⁻¹ • (y-x)) by fun_prop) hy))
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_lt_iff₀ hr,mul_one] at h
  rwa [mem_ball,dist_eq_norm]

private theorem dilation_deriv (hu : Integrable u μB)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, u y * ψ (s • (y-x)) ∂μB)
      (∫ y, u y * fderiv ℝ ψ (t • (y-x)) (y-x) ∂μB) t := by
  let p (s : ℝ) (y : X) := s • (y-x)
  let F (s : ℝ) (y : X) := u y * ψ (p s y)
  let G (s : ℝ) (y : X) := u y * fderiv ℝ ψ (p s y) (y-x)
  have cp (s) : Continuous (p s) := by unfold p; fun_prop
  have cp' (y : X) (s : ℝ) : HasDerivAt (fun t => p t y) (y-x) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (y-x))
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

/-- Pair a test function on the unit ball with the homogeneously
renormalized scalar function at scale `r`. -/
@[expose] def dlsRateTest (u ψ : X → ℝ) (x : X) (R α r : ℝ) :=
  r^(-((m:ℝ)+α)) * ∫ y in ball x R, u y * ψ (r⁻¹ • (y-x))

set_option maxHeartbeats 500000 in
theorem dls_rate_test_deriv
    (hu : MemLp u 2 μB) {G : Fin m → X → ℝ} (hG : ∀ j, MemLp (G j) 2 μB)
    (hd : ∀ j, IsWeakPartial B u (G j) j)
    (hv : MemLp v 2 μB) (he : ∀ y, v y = (∑ j, (y-x) j * G j y) - α * u y)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ 𝔹)
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (dlsRateTest u ψ x R α)
      (r^(-((m:ℝ)+α)-1) * ∫ y in ball x r, v y * ψ (r⁻¹ • (y-x))) r := by
  let : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let p (y : X) := r⁻¹ • (y-x)
  have hsp := dilated_support (x:=x) hs hr.1
  have hp : HasCompactSupport (ψ ∘ p) :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _)
      (hsp.trans ball_subset_closedBall)
  have cp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have hf := dls_defect_weak_test (Ω := ⟨B,isOpen_ball⟩) (x:=x) (α:=α) isBounded_ball hu hG hd
    (hv.integrable (by norm_num)) he (hψ.comp cp) hp (hsp.trans (ball_subset_ball hr.2.le))
  have hper (y : X) : fderiv ℝ (ψ ∘ p) y (y-x) = r⁻¹ * fderiv ℝ ψ (p y) (y-x) := by
    have h : HasFDerivAt p (r⁻¹ • ContinuousLinearMap.id ℝ X) y :=
      ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const x).const_smul r⁻¹
    rw [((hψ.differentiable (by simp) _).hasFDerivAt.comp y h).fderiv]
    simp
  simp_rw [hper,show ∀ a b : ℝ, a * (r⁻¹ * b) = r⁻¹ * (a * b) from fun a b =>
    mul_left_comm a _ b,integral_const_mul] at hf
  have heq : (∫ y in ball x r, v y * ψ (p y)) = ∫ y in ball x R, v y * ψ (p y) := by
    have hzero (y : X) (hy : y ∉ ball x r) : v y * ψ (p y) = 0 :=
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (f:=ψ ∘ p) (fun h => hy (hsp h)))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
        hzero y (fun h => hy (ball_subset_ball hr.2.le h)))]
  let β := (m:ℝ)+α
  have hi := (hasDerivAt_id' r).inv hr.1.ne'
  have h := (Real.hasDerivAt_rpow_const (p:= -β) (Or.inl hr.1.ne')).mul
    ((dilation_deriv (hu.integrable (by norm_num)) hψ hc r⁻¹).comp r hi)
  change r⁻¹ * (∫ y in ball x R, u y * fderiv ℝ ψ (p y) (y-x)) =
    -β * (∫ y in ball x R, u y * ψ (p y)) - ∫ y in ball x R, v y * ψ (p y) at hf
  change HasDerivAt _ (r^(-β-1)*(∫ y in ball x r, v y * ψ (p y))) _
  have hv' : (∫ y in ball x R, v y * ψ (p y)) = -β * (∫ y in ball x R, u y * ψ (p y)) -
      r⁻¹ * (∫ y in ball x R, u y * fderiv ℝ ψ (p y) (y-x)) := by linarith
  rw [heq,hv']
  convert h using 1 <;> try rfl
  simp only [Function.comp_apply,p]
  rw [Real.rpow_sub_one hr.1.ne']
  have hr' := hr.1
  field_simp
  ring

end LeanGeometry.QValued
