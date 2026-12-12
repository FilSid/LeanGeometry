module

public import LeanGeometry.GMT.QValued.DLSTraceAll
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-! # A boundary layer estimate for weak closure of traces

DLS Definition 2.9 and Propositions 2.10, 4.5. For p > 1 a uniform
gradient bound gives a uniformly small L¹ gradient integral in a thin
boundary layer. The W¹,¹ trace bound applied after multiplication by a
smooth cutoff gives strong convergence of traces in L¹. The proof
does not require a weakly convergent subsequence of the gradients.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set Metric TauCeti
open scoped ENNReal ContDiff Topology Gradient
variable {n : ℕ} {Ω : Opens (Source (n+1))} {p : ℝ≥0∞}
local notation "X" => Source (n+1)
local notation "𝓥" => volume.restrict (Ω : Set X)

private theorem layer_small (hb : IsBounded (Ω : Set X))
    (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ (Ω : Set X), IsCompact K ∧ ∀ g : Lp X p 𝓥,
      (eLpNorm (Kᶜ.indicator (g : X → X)) 1 𝓥).toReal ≤ ε * ‖g‖ := by
  let r := 1 - 1 / p.toReal
  have hr : 0 < r := by
    by_cases ht : p = ⊤
    · simp [r,ht]
    have ht' : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).mpr hp
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht')).mpr ht')
  have hδ : (ENNReal.ofReal ε) ^ r⁻¹ ≠ 0 := (ENNReal.rpow_pos_of_nonneg
    (ENNReal.ofReal_pos.mpr hε) (inv_nonneg.mpr hr.le)).ne'
  obtain ⟨K,hK,hc,hs⟩ := Ω.isOpen.measurableSet.exists_isCompact_sdiff_lt (μ := volume) hb.measure_lt_top.ne hδ
  have hk := hc.isClosed.measurableSet.compl
  have h𝓥 : (𝓥).restrict Kᶜ univ ^ r < ENNReal.ofReal ε := by
    have ht := ENNReal.rpow_lt_rpow hs hr
    rw [ENNReal.rpow_inv_rpow hr.ne'] at ht
    rwa [Measure.restrict_apply_univ,Measure.restrict_apply hk,inter_comm,← sdiff_eq]
  refine ⟨K,hK,hc,fun g => ?_⟩
  have hv := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le
    ((Lp.aestronglyMeasurable g).mono_measure (Measure.restrict_le_self (s := Kᶜ)))
  rw [ENNReal.toReal_one,div_one] at hv
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hk.nullMeasurableSet]
  have hf := (Lp.memLp g).eLpNorm_ne_top
  apply (ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top)
    (hv.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) h𝓥.le))).trans
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hε.le,Lp.norm_def,mul_comm]

private theorem layer_norm {K : Set X} (hc : IsCompact K) {ψ : X → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hr : range ψ ⊆ Icc 0 1) (ht : tsupport ψ ⊆ Kᶜ)
    (hM : 0 ≤ M) (ha : ∀ x ∈ Ω, |ψ x| ≤ M) (hg : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (v : W1p volume Ω 1) :
    ‖W1p.contDiffSMul ψ hψ hM ha hg v‖ ≤
      (1+M) * ‖W1p.value v‖ + (eLpNorm (Kᶜ.indicator (W1p.gradient v : X → X)) 1 𝓥).toReal := by
  let u := W1p.contDiffSMul ψ hψ hM ha hg v
  have hle (x : X) : ‖ψ x‖ ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := hr (mem_range_self x)
    rwa [Real.norm_eq_abs,abs_of_nonneg h₁]
  have hv : ‖W1p.value u‖ ≤ ‖W1p.value v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM ha hg v] with x hx
    rw [hx,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hle x)
  have hA₀ := ((Lp.memLp (W1p.gradient v)).indicator
    hc.isClosed.measurableSet.compl.nullMeasurableSet)
  have hA := hA₀.norm
  have hB := (Lp.memLp (W1p.value v)).norm
  let A := hA.toLp _
  let B := hB.toLp _
  have hu : ‖W1p.gradient u‖ ≤ ‖A + M • B‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [W1p.gradient_contDiffSMul_ae hψ hM ha hg v,Lp.coeFn_add A (M • B),
      Lp.coeFn_smul M B,hA.coeFn_toLp,hB.coeFn_toLp,ae_restrict_mem Ω.isOpen.measurableSet]
      with x hx hsum hsm he hf hxΩ
    rw [hx,hsum,Pi.add_apply,hsm,Pi.smul_apply,he,hf,smul_eq_mul]
    refine (norm_add_le _ _).trans (le_trans ?_ (Real.le_norm_self _))
    rw [norm_smul,norm_smul,mul_comm M]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hg x hxΩ) (norm_nonneg _))
    by_cases hk : x ∈ Kᶜ
    · rw [indicator_of_mem hk]
      exact mul_le_of_le_one_left (norm_nonneg _) (hle x)
    rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hk),norm_zero,zero_mul]
    exact norm_nonneg _
  refine (W1p.norm_le_norm_value_add_norm_gradient u).trans
    ((add_le_add hv (hu.trans (norm_add_le _ _))).trans ?_)
  have he : ‖B‖ = ‖W1p.value v‖ := by
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.value v)),Lp.norm_def]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hM,he,Lp.norm_toLp,eLpNorm_norm _ hA₀.aestronglyMeasurable]
  exact le_of_eq (by ring)

variable [Fact (1 ≤ p)]

private theorem same_trace_near_boundary (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (w : W1p volume Ω p) (u : W1p volume Ω 1)
    {s : Set X} (ho : IsOpen s) (hs : frontier (Ω : Set X) ⊆ s)
    (he : ∀ᵐ x ∂𝓥, x ∈ s → W1p.value u x = W1p.value w x) :
    (dlsScalarTraceAt h hb 1 u : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω] dlsScalarTraceAt h hb p w := by
  apply (dls_ballAverage_iff_trace_all h hb (w := u) EventuallyEq.rfl).mp
  have ht : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL u) (dlsScalarTraceAt h hb p w) := by
    filter_upwards [dls_ae_frontier Ω,dlsScalarTraceAt_mean h hb w] with y hy hw
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hs hy))
    apply hw.congr'
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    apply average_congr
    have hv : (W1p.valueL u : X → ℝ) =ᵐ[volume.restrict (ball y r ∩ (Ω : Set X))] W1p.valueL w := by
      rw [W1p.valueL_apply,W1p.valueL_apply]
      filter_upwards [ae_restrict_mem ((isOpen_ball.inter Ω.isOpen).measurableSet),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right he] with x hx hx'
      exact hx' (hsub (ball_subset_ball hr.2.le hx.1))
    exact hv.symm.fun_comp (fun z => |z - dlsScalarTraceAt h hb p w y|)
  let : IsFiniteMeasure (𝓥) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact ht.ballAverage (dls_ae_frontier Ω) ((Lp.memLp _).integrable le_rfl)

set_option maxHeartbeats 600000 in
/-- A small coefficient on the gradient term is possible at exactly
the exponents where Hölder controls integrals on small sets. -/
theorem dls_trace_layer_estimate (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W1p volume Ω p,
      (eLpNorm (dlsScalarTraceAt h hb p w) 1 (dlsBoundaryMeasure Ω)).toReal ≤
        ‖dlsScalarTraceAt h hb 1‖ *
          (C * (eLpNorm (W1p.value w) 1 𝓥).toReal + ε * ‖W1p.gradient w‖) := by
  obtain ⟨K,hK,hc,hs⟩ := layer_small hb hp hε
  have hfr : IsCompact (frontier (Ω : Set X)) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hsub : frontier (Ω : Set X) ⊆ Kᶜ := by
    rw [Ω.isOpen.frontier_eq]
    exact fun _ hx hxK => hx.2 (hK hxK)
  obtain ⟨ψ,hψ,hr,hone,hcomp,ht⟩ := hfr.exists_contDiff_cutoff hc.isClosed.isOpen_compl hsub
  obtain ⟨M,hM,ha,hg⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcomp
  refine ⟨1+M,by positivity,fun w => ?_⟩
  obtain ⟨v,hv,hgv⟩ := dls_lower_w1p hb (p := 1) hp.le w
  let u := W1p.contDiffSMul ψ hψ hM (fun x _ => ha x) (fun x _ => hg x) v
  have he : (dlsScalarTraceAt h hb 1 u : X → ℝ) =ᵐ[dlsBoundaryMeasure Ω]
      dlsScalarTraceAt h hb p w := by
    refine same_trace_near_boundary h hb w u isOpen_interior hone ?_
    rw [W1p.valueL_apply,W1p.valueL_apply] at hv
    filter_upwards [hv,W1p.value_contDiffSMul_ae hψ hM (fun x _ => ha x)
      (fun x _ => hg x) v] with x hx hval hxs
    have h1 : ψ x = 1 := (show x ∈ ψ ⁻¹' ({1} : Set ℝ) from interior_subset hxs)
    rw [hval,h1,one_smul,hx]
  rw [← eLpNorm_congr_ae he,← Lp.norm_def]
  apply ((dlsScalarTraceAt h hb 1).le_opNorm u).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (layer_norm hc hψ hr ht hM (fun x _ => ha x) (fun x _ => hg x) v).trans ?_
  rw [W1p.valueL_apply,W1p.valueL_apply] at hv
  have hi : Kᶜ.indicator (W1p.gradient v : X → X) =ᵐ[𝓥] Kᶜ.indicator (W1p.gradient w : X → X) := by
    filter_upwards [hgv] with x hx
    by_cases hxx : x ∈ Kᶜ
    · rw [indicator_of_mem hxx,indicator_of_mem hxx,hx]
    rw [indicator_of_notMem hxx,indicator_of_notMem hxx]
  rw [Lp.norm_def (W1p.value v),eLpNorm_congr_ae hv,eLpNorm_congr_ae hi]
  exact add_le_add le_rfl (hs _)

end LeanGeometry.QValued
