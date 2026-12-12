module

public import LeanGeometry.GMT.QValued.DLSComplexInterior
public import LeanGeometry.GMT.QValued.DLSInteriorDensity

/-! # Density limits and inverse power branches

Near a point of the unit circle away from the chosen cut, the inverse
branch has bounded pointwise Lipschitz quotient. For the change of
variables its forward Jacobian is at most Q² on the disk. Together these
bounds preserve the interior density filter used for weak traces.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝔻" => (ball (0:ℂ) 1)

variable {Q : ℕ}

/-- Inverse branch in Euclidean disk coordinates. -/
@[expose] def dlsRootPoint (i : Fin Q) (x : Source 2) :=
  dlsPlane (dlsRootBranch i (dlsPlane.symm x))

theorem dlsRootPoint_mem (i : Fin Q) {x : Source 2} (hx : x ∈ 𝔹) : dlsRootPoint i x ∈ 𝔹 := by
  have he : dlsPlane.symm x ∈ 𝔻 := by simpa only [mem_ball,dist_zero_right,dlsPlane.symm.norm_map] using hx
  simpa [dlsRootPoint,mem_ball] using dlsRootBranch_mem_disk i he

private theorem rootPoint_integral {w : Source 2 → ℝ} (hw : IntegrableOn w 𝔹)
    (hn : ∀ x ∈ 𝔹, 0 ≤ w x) (i : Fin Q) :
    IntegrableOn (w ∘ dlsRootPoint i) 𝔹 ∧
    (∫ x in 𝔹, w (dlsRootPoint i x)) ≤ (Q:ℝ)^2 * ∫ z in 𝔹, w z := by
  let F := w ∘ dlsPlane
  let G := F ∘ dlsRootBranch i
  have hmp := dls_ball_measurePreserving dlsPlane
  have he : MeasurableEmbedding dlsPlane := dlsPlane.toHomeomorph.measurableEmbedding
  have hF : IntegrableOn F 𝔻 := hmp.integrable_comp_of_integrable hw
  have hF' (z) (hz : z ∈ 𝔻) : 0 ≤ F z := hn _ (by simpa [mem_ball] using hz)
  have hS : dlsRootSector i ⊆ 𝔻 := fun _ h => h.1.1
  have hJ : IntegrableOn (fun z => dlsPowerJac Q z * F z) 𝔻 := by
    refine Integrable.bdd_mul hF
      (show Continuous (dlsPowerJac Q) by unfold dlsPowerJac; fun_prop).aestronglyMeasurable
      (c := (Q:ℝ)^2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ dlsPowerJac Q z from sq_nonneg _)]
    exact dlsPowerJac_le hz Q
  have heq : EqOn (fun z => dlsPowerJac Q z • G (z^Q)) (fun z => dlsPowerJac Q z * F z)
      (dlsRootSector i) := by
    intro z hz
    exact congrArg (fun a => dlsPowerJac Q z * F a) hz.2
  have hg := (dlsPowerJac_sector i G).1.mpr
    ((hJ.mono_set hS).congr_fun heq.symm (dlsRootSector_measurable i))
  refine ⟨(dls_ball_measurePreserving dlsPlane.symm).integrable_comp_of_integrable hg,?_⟩
  rw [show (∫ x in 𝔹, w (dlsRootPoint i x)) = ∫ x in 𝔻, G x from
    (dls_ball_measurePreserving dlsPlane.symm).integral_comp
      dlsPlane.symm.toHomeomorph.measurableEmbedding G,← (dlsPowerJac_sector i G).2,
      setIntegral_congr_fun (dlsRootSector_measurable i) heq,
      ← hmp.integral_comp he w,← integral_const_mul]
  refine (setIntegral_mono_set hJ ?_ (Eventually.of_forall fun _ h => hS h)).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact mul_nonneg (sq_nonneg _) (hF' z hz)
  · exact setIntegral_mono_on hJ (Integrable.const_mul hF ((Q:ℝ)^2)) measurableSet_ball
      fun z hz => mul_le_mul_of_nonneg_right (dlsPowerJac_le hz Q) (hF' z hz)

private theorem rootPoint_local {w : Source 2 → ℝ} (hw : IntegrableOn w 𝔹)
    (hn : ∀ x ∈ 𝔹, 0 ≤ w x) (i : Fin Q) {s t : Set (Source 2)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hs' : s ⊆ 𝔹) (ht' : t ⊆ 𝔹)
    (h : MapsTo (dlsRootPoint i) s t) :
    (∫ x in s, w (dlsRootPoint i x)) ≤ (Q:ℝ)^2 * ∫ z in t, w z := by
  have hp (x) (hx : x ∈ 𝔹) : 0 ≤ t.indicator w x := by
    by_cases hx' : x ∈ t
    · rw [indicator_of_mem hx']
      exact hn _ hx
    · rw [indicator_of_notMem hx']
  obtain ⟨hi,he⟩ := rootPoint_integral (hw.indicator ht) hp i
  rw [setIntegral_indicator ht,inter_eq_self_of_subset_right ht'] at he
  have heq : EqOn (fun x => w (dlsRootPoint i x)) (t.indicator w ∘ dlsRootPoint i) s :=
    fun _ hx => (indicator_of_mem (h hx) w).symm
  rw [setIntegral_congr_fun hs heq]
  refine (setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ hx => hs' hx)).trans he
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hp _ (dlsRootPoint_mem i hx)


theorem dlsRootPoint_norm (i : Fin Q) {x : Source 2} (hx : ‖x‖ = 1) :
    ‖dlsRootPoint i x‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.zero_lt_of_lt i.isLt).ne').mp
  rw [dlsRootPoint,dlsPlane.norm_map,← norm_pow,dlsRootBranch_pow,
    dlsPlane.symm.norm_map,hx,one_pow]

private theorem cap_volume {x : Source 2} (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1) : 0 < volume.real (ball x r ∩ 𝔹) ∧
    (r/2)^2 * volume.real 𝔹 ≤ volume.real (ball x r ∩ 𝔹) ∧
    volume.real (ball x r ∩ 𝔹) ≤ r^2 * volume.real 𝔹 := by
  let y := (1-r/2) • x
  have hy : ‖y‖ = 1-r/2 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1-r/2),hx,mul_one]
  have hd : dist y x = r/2 := by
    have he : y - x = (-r/2) • x := by
      rw [show (-r/2) = (1-r/2)-1 by ring,sub_smul,one_smul]
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith : -r/2 < 0),hx]
    ring
  have hsub : ball y (r/2) ⊆ ball x r ∩ 𝔹 := by
    intro z hz
    rw [mem_ball] at hz
    exact ⟨mem_ball.mpr (by linarith [dist_triangle z y x]),
      mem_ball.mpr (by linarith [dist_triangle z y 0,dist_zero_right y])⟩
  have he (z : Source 2) (a : ℝ) (ha : 0 < a) :
      volume.real (ball z a) = a^2 * volume.real 𝔹 := by
    rw [Measure.real_def,Measure.addHaar_ball volume z ha.le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [Measure.real_def]
  have hp : 0 < volume.real (ball y (r/2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume y (by positivity : 0 < r/2)).ne'
      measure_ball_lt_top.ne
  have h₁ := measureReal_mono (μ := volume) hsub
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  refine ⟨hp.trans_le h₁,?_,?_⟩
  · rwa [← he y (r/2) (by positivity)]
  · rw [← he x r hr]
    exact measureReal_mono inter_subset_left measure_ball_lt_top.ne

private theorem rootPoint_control (i : Fin Q) {x : Source 2}
    (hx : dlsPlane.symm x ∈ Complex.slitPlane) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ r ∈ Ioo 0 δ,
      MapsTo (dlsRootPoint i) (ball x r ∩ 𝔹) (ball (dlsRootPoint i x) (C*r) ∩ 𝔹) := by
  obtain ⟨C,hC,hb⟩ := (dlsRootBranch_hasDerivAt i hx).isBigO_sub.exists_pos
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hb.bound
  refine ⟨C,hC,δ,hδ,fun r hr z hz => ⟨?_,dlsRootPoint_mem i hz.2⟩⟩
  have h₁ := mem_ball.mp hz.1
  have h₂ : dlsPlane.symm z ∈ ball (dlsPlane.symm x) δ := by
    rw [mem_ball,dlsPlane.symm.isometry.dist_eq]
    exact h₁.trans hr.2
  have h₃ := hs h₂
  rw [mem_ball,dlsRootPoint,dlsRootPoint,dlsPlane.isometry.dist_eq]
  simp only [mem_ofPred_eq,← dist_eq_norm,dlsPlane.symm.isometry.dist_eq] at h₃
  exact h₃.trans_lt (mul_lt_mul_of_pos_left h₁ hC)


private theorem ratio_bound {u v a b k c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ k) (hv : 0 ≤ v) (h : u ≤ k*v) (hs : b ≤ c*a) :
    a⁻¹ * u ≤ (k*c) * (b⁻¹ * v) := by
  rw [← div_eq_inv_mul,← div_eq_inv_mul,← mul_div_assoc,div_le_div_iff₀ ha hb]
  exact (mul_le_mul_of_nonneg_right h hb.le).trans
    ((mul_le_mul_of_nonneg_left hs (mul_nonneg hk hv)).trans_eq (by ring))

/-- Each regular boundary branch transports interior density limits. -/
theorem dlsRootPoint_density (i : Fin Q) {x : Source 2} (hx : ‖x‖ = 1)
    (hreg : dlsPlane.symm x ∈ Complex.slitPlane) :
    Tendsto (dlsRootPoint i) (dlsInteriorDensity (dlsUnitBall (Source 2)) x)
      (dlsInteriorDensity (dlsUnitBall (Source 2)) (dlsRootPoint i x)) := by
  intro s hs
  obtain ⟨w,hn,hi,ht,hw⟩ := hs
  have hy := dlsRootPoint_norm i hx
  have hint : IntegrableOn w 𝔹 := by
    refine (hi 3 (by norm_num)).mono_set fun z hz => ⟨?_,hz⟩
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_ball,dist_eq_norm]
    linarith [norm_sub_le z (dlsRootPoint i x)]
  have hw' (z) (hz : z ∈ 𝔹) : 0 ≤ (w ∘ dlsRootPoint i) z := hn _ (dlsRootPoint_mem i hz)
  refine ⟨w ∘ dlsRootPoint i,hw',fun _ _ => (rootPoint_integral hint hn i).1.mono_set
    inter_subset_right,?_,fun z hz h => hw _ (dlsRootPoint_mem i hz) h⟩
  obtain ⟨C,hC,δ,hδ,hc⟩ := rootPoint_control i hreg
  have hmul : Tendsto (fun r => C*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,mul_zero] using (tendsto_const_nhds (x := C)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hC hr
  have hl := (ht.comp hmul).const_mul ((Q:ℝ)^2 * (4*C^2))
  rw [mul_zero] at hl
  refine squeeze_zero' (.of_forall fun r => ?_) ?_ hl
  · rw [setAverage_eq,smul_eq_mul]
    exact mul_nonneg (by positivity) (setIntegral_nonneg (isOpen_ball.inter isOpen_ball).measurableSet
      (fun z hz => hw' z hz.2))
  filter_upwards [Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT zero_lt_one,
    hmul.eventually (Ioo_mem_nhdsGT zero_lt_one)] with r hr h₁ h₂
  have h₃ := cap_volume hx h₁.1 h₁.2
  have h₄ := cap_volume hy h₂.1 h₂.2
  have h₅ := rootPoint_local hint hn i (isOpen_ball.inter isOpen_ball).measurableSet
    (isOpen_ball.inter isOpen_ball).measurableSet inter_subset_right inter_subset_right (hc r hr)
  simp only [Function.comp_apply,setAverage_eq,smul_eq_mul]
  exact ratio_bound h₃.1 h₄.1 (sq_nonneg _)
    (setIntegral_nonneg (isOpen_ball.inter isOpen_ball).measurableSet (fun _ hz => hn _ hz.2)) h₅
    (h₄.2.2.trans ((le_of_eq (by ring : (C*r)^2 * volume.real 𝔹 =
      4*C^2*((r/2)^2 * volume.real 𝔹))).trans
        (mul_le_mul_of_nonneg_left h₃.2.1 (by positivity))))

end LeanGeometry.QValued
