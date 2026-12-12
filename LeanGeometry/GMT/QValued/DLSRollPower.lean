module

public import LeanGeometry.GMT.QValued.DLSRollChart
public import LeanGeometry.GMT.QValued.DLSComplexOrbit

/-! # Conformal power pullback of weak gradients on the disk -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔻" => ball (0:ℂ) 1
local notation "𝒰" => dlsUnitBall ℂ
local notation "μ" => volume.restrict 𝔻


private theorem integrable_pullback (hP : 0 < P) {k : ℂ → ℝ} (hk : IntegrableOn k 𝔻) :
    Integrable (fun z => dlsPowerJac P z • k (z^P)) μ := by
  rw [← dls_disk_restrict_ne,← dlsRootSector_union hP]
  exact integrableOn_iUnion_of_summable_integral_norm
    (fun i => (dlsPowerJac_sector i k).1.mp hk) Summable.of_finite

theorem dlsPower_quasiMeasurePreserving (hP : 0 < P) :
    QuasiMeasurePreserving (fun z => z^P) μ μ := by
  have hm : Measurable (fun z : ℂ => z^P) := by fun_prop
  refine ⟨hm.aemeasurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs he
  let k := s.indicator (fun _ => (1:ℝ))
  have hk : k =ᵐ[μ] 0 := by
    filter_upwards [show ∀ᵐ z ∂μ, z ∉ s from compl_mem_ae_iff.mpr he] with z hz
    exact indicator_of_notMem hz _
  have hki : IntegrableOn k 𝔻 := (integrable_zero _ _ _).congr hk.symm
  have h := dlsPowerJac_integral hP hki
  simp only [integral_congr_ae hk,Pi.zero_apply,integral_zero,smul_zero] at h
  have hn : 0 ≤ᵐ[μ] fun z => dlsPowerJac P z • k (z^P) :=
    .of_forall fun z => mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [Measure.map_apply hm hs,← compl_mem_ae_iff]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (integrable_pullback hP hki)).mp h,
    show ∀ᵐ z ∂μ, z ≠ 0 from compl_mem_ae_iff.mpr (measure_singleton (0:ℂ))] with z hz hz'
  intro hz''
  change z^P ∈ s at hz''
  change dlsPowerJac P z * k (z^P) = 0 at hz
  rw [show k (z^P) = 1 from indicator_of_mem hz'' _,mul_one] at hz
  have hd : (P:ℂ) * z^(P-1) ≠ 0 := mul_ne_zero (by exact_mod_cast hP.ne') (pow_ne_zero _ hz')
  unfold dlsPowerJac at hz
  exact (by positivity : 0 < ‖(P:ℂ) * z^(P-1)‖^2).ne' hz

variable {u : ℂ → Source n} {A : ℂ → ℂ →L[ℝ] Source n}

private theorem power_density (A : ℂ →L[ℝ] Source n) (P : ℕ) (z : ℂ) :
    dlsPlaneDensity (A.comp (dlsPowerDifferential P z)) =
      dlsPowerJac P z • dlsPlaneDensity A := by
  rw [dlsPowerJac,smul_eq_mul,← dlsPlaneDensity_mul]
  change ‖A (1 * _)‖^2 + _ = _
  rw [one_mul]
  rfl

private theorem power_memLp (hP : 0 < P) (hu : DLSBallGradient u A) (v : ℂ) :
    MemLp (fun z => A (z^P) (dlsPowerDifferential P z v)) 2 μ := by
  let w (z : ℂ) := v * ((P:ℂ) * z^(P-1))
  have hw : Measurable w := by unfold w;fun_prop
  have he : (fun z => A (z^P) (dlsPowerDifferential P z v)) = fun z : ℂ =>
      (w z).re • A (z^P) 1 + (w z).im • A (z^P) Complex.I := by
    funext z
    change A (z^P) (w z) = _
    rw [← map_smul,← map_smul,← map_add]
    simp only [Complex.real_smul,mul_one,Complex.re_add_im]
  have hm : AEStronglyMeasurable (fun z => A (z^P) (dlsPowerDifferential P z v)) μ := by
    rw [he]
    have h (a : ℂ) := (hu.2.1 a).aestronglyMeasurable.comp_quasiMeasurePreserving
      (dlsPower_quasiMeasurePreserving hP)
    exact ((Complex.measurable_re.comp hw).aestronglyMeasurable.smul (h 1)).add
      ((Complex.measurable_im.comp hw).aestronglyMeasurable.smul (h Complex.I))
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hI : Integrable
      (fun z => dlsPlaneDensity ((A (z^P)).comp (dlsPowerDifferential P z))) μ := by
    simp_rw [power_density]
    exact integrable_pullback hP hu.integrable_density
  refine (hI.const_mul (‖v‖^2)).mono' (hm.norm.pow 2) (.of_forall ?_)
  intro z
  rw [Real.norm_of_nonneg (sq_nonneg _),← dlsPlaneDensity_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

set_option maxHeartbeats 360000 in
theorem DLSBallGradient.power (hu : DLSBallGradient u A) (hP : 0 < P)
    (hc : ContinuousOn u (closedBall (0:ℂ) 1)) :
    ∃ D, DLSBallGradient (fun z => u (z^P)) D ∧
      (∫ z in 𝔻, dlsPlaneDensity (D z)) = P * ∫ z in 𝔻, dlsPlaneDensity (A z) := by
  let D (z : ℂ) := (A (z^P)).comp (dlsPowerDifferential P z)
  have hm : ContinuousOn (fun z : ℂ => u (z^P)) (closedBall 0 1) := by
    apply hc.comp' (by fun_prop)
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz ⊢
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  have hm' : MemLp (fun z => u (z^P)) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm ((hm.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball)]
    exact ((hm.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine ⟨D,⟨hm',power_memLp hP hu,?_⟩,?_⟩
  · apply hasWeakFDerivOn_iff.mpr
    intro v
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
    let L (i : Fin n) := e.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i)
    have sum (a : Source n) : ∑ i, L i (a i) = a := by
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).injective
      rw [map_sum]
      change ∑ i, Pi.single i (a i) = a.ofLp
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    have hd (i : Fin n) : HasWeakLineDerivOn volume 𝒰 (fun z => u (z^P) i)
        (fun z => D z v i) v := by
      let π := EuclideanSpace.proj (𝕜:=ℝ) i
      refine dls_weak_line_of_local_punctured (π.comp_memLp' hm')
        (π.comp_memLp' (power_memLp hP hu v)) ?_
      exact fun _ hz hne => dlsPower_local_line hP (hu.clm π) v hz hne
    have h := HasWeakLineDerivOn.sum (w := fun i z => L i (u (z^P) i))
      (w' := fun i z => L i (D z v i)) Finset.univ
      (fun i _ => (hd i).clm_comp (L i))
    simp_rw [sum] at h
    exact h
  · unfold D
    simp_rw [power_density]
    exact dlsPowerJac_integral hP hu.integrable_density

end LeanGeometry.QValued
