module

public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Whole-space extension for all Sobolev exponents

For DLS Propositions 2.11 and 4.6, localize near the boundary, flatten
the charts and reflect. Smooth cutoffs glue the local extensions. The
open mapping theorem gives a uniform extension bound. This also applies
at the endpoint p = ∞ because no density argument is required.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set Metric
open scoped ContDiff Topology Distributions

variable {p : ENNReal} [Fact (1 ≤ p)]

/-- Transfer a localized Sobolev function between domains that agree on
the support of a smooth cutoff. -/
theorem dls_cutoff_transfer_all {m : ℕ} {Ω V : Opens (Source m)} {ψ : Source m → ℝ}
    (he : ∀ x ∈ tsupport ψ, x ∈ Ω ↔ x ∈ V) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ L : W1p volume Ω p →L[ℝ] W1p volume V p,
      ∀ w, (W1p.valueL (L w) : Source m → ℝ) =ᵐ[volume.restrict (V : Set (Source m))]
        (fun x => ψ x * W1p.valueL w x) := by
  let U := Ω ⊓ V
  have hΩ : U ≤ Ω := inf_le_left
  have hV : U ≤ V := inf_le_right
  have hsub : (V : Set (Source m)) ∩ tsupport ψ ⊆ U :=
    fun x hx => ⟨(he x hx.2).mpr hx.1,hx.1⟩
  obtain ⟨M,hM,hb,hg⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hc
  let A : W1p volume U p →L[ℝ] W1p volume V p :=
    W1p.localizeL hV ψ hψ hM (fun x _ => hb x) (fun x _ => hg x) hsub
  refine ⟨A.comp (W1p.restrictL hΩ),fun w => ?_⟩
  rw [ContinuousLinearMap.comp_apply,W1p.valueL_apply]
  have hu := (ae_restrict_iff' U.isOpen.measurableSet).mp (W1p.value_restrictL_ae hΩ w)
  filter_upwards [W1p.value_localizeL_ae hV hψ hM (fun x _ => hb x) (fun x _ => hg x)
    hsub (W1p.restrictL hΩ w),ae_restrict_of_ae hu,ae_restrict_mem V.isOpen.measurableSet]
    with x hx hxu hxv
  rw [hx]
  by_cases h : x ∈ (U : Set (Source m))
  · rw [indicator_of_mem h,hxu h,smul_eq_mul,W1p.valueL_apply]
  · have hz : x ∉ tsupport ψ := fun ht => h (hsub ⟨hxv,ht⟩)
    rw [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport hz,zero_mul]

variable {n : ℕ} {Ω : Opens (Source (n+1))}

local notation "X" => Source (n+1)
local notation "𝓗" => normalHalfSpace (E := Source n) 0

private theorem dls_chart_extension (c : DLSTraceChart n) (w : W1p volume c.domain p) :
    ∃ u : W1p volume (⊤ : Opens X) p,
      (W1p.value u : X → ℝ) =ᵐ[volume.restrict (c.domain : Set X)] W1p.value w := by
  let u := W1p.compMeasurePreservingL (M := c.K) c.mp c.preimage_domain
    c.lip.locallyLipschitz.locallyLipschitzOn
    (fun _ _ => norm_fderiv_le_of_lipschitz ℝ c.lip) w
  let v := W1p.extendByReflectionL 0 u
  have hval := W1p.value_compMeasurePreservingL_ae (M := c.K) (U := ⊤) (V := ⊤)
    c.mp_symm (by simp) c.lip_symm.locallyLipschitz.locallyLipschitzOn
    (fun _ _ => norm_fderiv_le_of_lipschitz ℝ c.lip_symm) v
  simp only [Opens.coe_top,Measure.restrict_univ] at hval
  refine ⟨_, (hval.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_⟩
  have hr := W1p.value_restrictL_ae (le_top : 𝓗 ≤ ⊤) (W1p.extendByReflectionL 0 u)
  rw [W1p.restrictL_extendByReflectionL] at hr
  have hp := W1p.value_compMeasurePreservingL_ae (M := c.K) c.mp c.preimage_domain
    c.lip.locallyLipschitz.locallyLipschitzOn
    (fun _ _ => norm_fderiv_le_of_lipschitz ℝ c.lip) w
  have he := (ae_restrict_iff' (𝓗).isOpen.measurableSet).mp (hr.symm.trans hp)
  have h := c.mp_symm.quasiMeasurePreserving.ae he
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem c.domain.isOpen.measurableSet] with x hx hxd
  rw [c.domain_eq_preimage] at hxd
  simpa only [c.e.apply_symm_apply] using hx hxd

private theorem dls_extension_near (h : HasDLSBoundaryCharts Ω) (w : W1p volume Ω p)
    (y : X) (hy : y ∈ closure (Ω : Set X)) :
    ∃ (s : Set X) (u : W1p volume (⊤ : Opens X) p), IsOpen s ∧ y ∈ s ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set X), x ∈ s → W1p.value u x = W1p.value w x := by
  by_cases hi : y ∈ Ω
  · obtain ⟨ψ,hψ,_,hψone,hc,ht⟩ :=
      isCompact_singleton.exists_contDiff_cutoff Ω.isOpen (singleton_subset_iff.mpr hi)
    obtain ⟨L,hL⟩ := dls_cutoff_transfer_all (p := p) (Ω := Ω) (V := ⊤)
      (fun x hx => iff_of_true (ht hx) trivial) hψ hc
    have hu := hL w
    simp only [W1p.valueL_apply] at hu
    simp only [Opens.coe_top, Measure.restrict_univ] at hu
    refine ⟨interior (ψ ⁻¹' {1}),L w,isOpen_interior,hψone (mem_singleton y),?_⟩
    filter_upwards [ae_restrict_of_ae hu] with x hx hxi
    have hone : ψ x = 1 := show x ∈ ψ ⁻¹' ({1} : Set ℝ) from interior_subset hxi
    simpa only [hone,one_mul] using hx
  obtain ⟨c,s,hs,hys,he⟩ := h y ⟨hy,fun hx => hi (interior_subset hx)⟩
  obtain ⟨ψ,hψ,_,hψone,hc,ht⟩ :=
    isCompact_singleton.exists_contDiff_cutoff hs (singleton_subset_iff.mpr hys)
  obtain ⟨L,hL⟩ := dls_cutoff_transfer_all (p := p) (Ω := Ω) (V := c.domain)
    (fun x hx => he x (ht hx)) hψ hc
  have hv := hL w
  obtain ⟨u,hu⟩ := dls_chart_extension c (L w)
  refine ⟨s ∩ interior (ψ ⁻¹' {1}),u,hs.inter isOpen_interior,
    ⟨hys,hψone (mem_singleton y)⟩,?_⟩
  simp only [W1p.valueL_apply] at hv
  have hw := (ae_restrict_iff' c.domain.isOpen.measurableSet).mp (hu.trans hv)
  filter_upwards [ae_restrict_of_ae hw,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ hxs
  have hone : ψ x = 1 := show x ∈ ψ ⁻¹' ({1} : Set ℝ) from interior_subset hxs.2
  rw [hx ((he x hxs.1).mp hxΩ),hone,one_mul]

/-- Every scalar Sobolev function on a bounded domain with boundary
charts is the restriction of a whole-space Sobolev function. -/
theorem dls_w1p_extension_all (hb : Bornology.IsBounded (Ω : Set X)) (h : HasDLSBoundaryCharts Ω)
    (w : W1p volume Ω p) :
    ∃ u : W1p volume (⊤ : Opens X) p, W1p.restrictL (le_top : Ω ≤ ⊤) u = w := by
  let P (t : Set X) := ∃ (s : Set X) (u : W1p volume (⊤ : Opens X) p),
    IsOpen s ∧ IsCompact (closure t) ∧ closure t ⊆ s ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set X), x ∈ s → W1p.value u x = W1p.value w x
  have he : P ∅ := by
    exact ⟨∅,0,isOpen_empty,by simp,by simp,by simp⟩
  have hm : ∀ ⦃s t⦄, s ⊆ t → P t → P s := by
    rintro s t hst ⟨A,u,hA,hct,htA,hu⟩
    exact ⟨A,u,hA,hct.of_isClosed_subset isClosed_closure (closure_mono hst),
      (closure_mono hst).trans htA,hu⟩
  have hun : ∀ ⦃s t⦄, P s → P t → P (s ∪ t) := by
    rintro s t ⟨A,u,hA,hcs,hsA,hu⟩ ⟨B,v,hB,hct,htB,hv⟩
    obtain ⟨ψ,M,hψ,_,hψone,_,ht,hM,hb',hg⟩ := hcs.exists_contDiff_cutoff_with_bounds hA hsA
    let z := W1p.contDiffSMul ψ hψ hM (fun x _ => hb' x) (fun x _ => hg x) (u - v)
    refine ⟨(A ∩ interior (ψ ⁻¹' {1})) ∪ B,v + z,(hA.inter isOpen_interior).union hB,
      by rw [closure_union]; exact hcs.union hct,?_,?_⟩
    · rw [closure_union]
      exact union_subset_union (subset_inter hsA hψone) htB
    have hadd := W1p.value_add_ae v z
    have hsub := W1p.value_sub_ae u v
    have hz := W1p.value_contDiffSMul_ae hψ hM (fun x _ => hb' x) (fun x _ => hg x) (u - v)
    simp only [Opens.coe_top,Measure.restrict_univ] at hadd hsub hz
    filter_upwards [hu,hv,ae_restrict_of_ae hadd,ae_restrict_of_ae hsub,ae_restrict_of_ae hz]
      with x hux hvx ha hs hzx hx
    rw [ha,Pi.add_apply,show W1p.value z x = _ from hzx,hs,Pi.sub_apply,smul_eq_mul]
    rcases hx with hx | hx
    · have hone : ψ x = 1 := show x ∈ ψ ⁻¹' ({1} : Set ℝ) from interior_subset hx.2
      rw [hone,one_mul,add_comm,sub_add_cancel,hux hx.1]
    · by_cases hxA : x ∈ A
      · rw [hux hxA,hvx hx,sub_self,mul_zero,add_zero]
      · rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hxA),zero_mul,add_zero,hvx hx]
  have hn : ∀ y ∈ closure (Ω : Set X), ∃ t ∈ 𝓝[closure (Ω : Set X)] y, P t := by
    intro y hy
    obtain ⟨s,u,hs,hys,hu⟩ := dls_extension_near h w y hy
    obtain ⟨δ,hδ,ht⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hys)
    refine ⟨closedBall y δ,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y hδ),s,u,hs,?_,?_,hu⟩
    · rw [isClosed_closedBall.closure_eq]
      exact isCompact_closedBall _ _
    · rwa [isClosed_closedBall.closure_eq]
  obtain ⟨s,u,_,_,hs,hu⟩ := hb.isCompact_closure.induction_on (p := P) he hm hun hn
  refine ⟨u,W1p.ext_value (Lp.ext ?_)⟩
  refine (W1p.value_restrictL_ae le_top u).trans ?_
  filter_upwards [hu,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  exact hx (hs (subset_closure (subset_closure hxΩ)))

/-- Uniform control of the extension on every bounded chart domain, for 1 ≤ p ≤ ∞. -/
theorem dls_w1p_extension_bound (hb : Bornology.IsBounded (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : W1p volume Ω p, ∃ u : W1p volume (⊤ : Opens X) p,
      (W1p.value u : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] W1p.value w ∧
        ‖u‖ ≤ C * ‖w‖ := by
  let R : W1p volume (⊤ : Opens X) p →L[ℝ] W1p volume Ω p := W1p.restrictL le_top
  obtain ⟨C,hC,he⟩ := R.exists_preimage_norm_le (dls_w1p_extension_all hb h)
  refine ⟨C,hC,fun w => ?_⟩
  obtain ⟨u,rfl,hu⟩ := he w
  exact ⟨u,(W1p.value_restrictL_ae le_top u).symm,hu⟩

end LeanGeometry.QValued
