module

public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
import LeanGeometry.GMT.QValued.DLSTraceLocalization
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density

/-! # Extension and density for scalar Sobolev functions

On the bounded domains of the Dirichlet problem in De Lellis–Spadaro,
Theorem 0.8, flattening and reflection give a local extension near each
boundary point. Smooth cutoffs glue these extensions on the compact
closure. Whole-space density then gives approximation in the Sobolev
norm by functions with continuous representatives on the closure.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set Metric
open scoped ContDiff Topology Distributions

variable {n : ℕ} {Ω : Opens (Source (n+1))}

local notation "X" => Source (n+1)
local notation "𝓗" => normalHalfSpace (E := Source n) 0

private theorem dls_chart_extension (c : DLSTraceChart n) (w : W1p volume c.domain 2) :
    ∃ u : W1p volume (⊤ : Opens X) 2,
      (W1p.value u : X → ℝ) =ᵐ[volume.restrict (c.domain : Set X)] W1p.value w := by
  let v := W1p.extendByReflectionL 0 (c.pull w)
  have hval := W1p.value_compMeasurePreservingL_ae (M := c.K) (U := ⊤) (V := ⊤)
    c.mp_symm (by simp) c.lip_symm.locallyLipschitz.locallyLipschitzOn
    (fun _ _ => norm_fderiv_le_of_lipschitz ℝ c.lip_symm) v
  simp only [Opens.coe_top,Measure.restrict_univ] at hval
  refine ⟨_, (hval.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_⟩
  have hr := W1p.value_restrictL_ae (le_top : 𝓗 ≤ ⊤) (W1p.extendByReflectionL 0 (c.pull w))
  rw [W1p.restrictL_extendByReflectionL] at hr
  have hp := c.pull_value w
  simp only [W1p.valueL_apply] at hp
  have he := (ae_restrict_iff' (𝓗).isOpen.measurableSet).mp (hr.symm.trans hp)
  have h := c.mp_symm.quasiMeasurePreserving.ae he
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem c.domain.isOpen.measurableSet] with x hx hxd
  rw [c.domain_eq_preimage] at hxd
  simpa only [c.e.apply_symm_apply] using hx hxd

private theorem dls_extension_near (h : HasDLSBoundaryCharts Ω) (w : W1p volume Ω 2)
    (y : X) (hy : y ∈ closure (Ω : Set X)) :
    ∃ (s : Set X) (u : W1p volume (⊤ : Opens X) 2), IsOpen s ∧ y ∈ s ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set X), x ∈ s → W1p.value u x = W1p.value w x := by
  by_cases hi : y ∈ Ω
  · obtain ⟨δ,hδ,ht⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hi)
    obtain ⟨u,hu,_⟩ := W1p.exists_top_value_gradient_ae_eq_on_of_isCompact
      (by simp) w (isCompact_closedBall y δ) ht
    exact ⟨ball y δ,u,isOpen_ball,mem_ball_self hδ,ae_restrict_of_ae
      (hu.mono fun _ hx hxb => hx (ball_subset_closedBall hxb))⟩
  obtain ⟨c,s,hs,hys,he⟩ := h y ⟨hy,fun hx => hi (interior_subset hx)⟩
  obtain ⟨ψ,hψ,_,hψone,hc,ht⟩ :=
    isCompact_singleton.exists_contDiff_cutoff hs (singleton_subset_iff.mpr hys)
  obtain ⟨v,hv,_⟩ := dls_trace_localize hs he w hψ hc ht
  obtain ⟨u,hu⟩ := dls_chart_extension c v
  refine ⟨s ∩ interior (ψ ⁻¹' {1}),u,hs.inter isOpen_interior,
    ⟨hys,hψone (mem_singleton y)⟩,?_⟩
  simp only [W1p.valueL_apply] at hv
  have hw := (ae_restrict_iff' c.domain.isOpen.measurableSet).mp (hu.trans hv)
  filter_upwards [ae_restrict_of_ae hw,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ hxs
  have hone : ψ x = 1 := show x ∈ ψ ⁻¹' ({1} : Set ℝ) from interior_subset hxs.2
  rw [hx ((he x hxs.1).mp hxΩ),hone,one_mul]

/-- Every scalar Sobolev function on a bounded domain with boundary
charts is the restriction of a whole-space Sobolev function. -/
theorem dls_w1p_extension (hb : Bornology.IsBounded (Ω : Set X)) (h : HasDLSBoundaryCharts Ω)
    (w : W1p volume Ω 2) :
    ∃ u : W1p volume (⊤ : Opens X) 2, W1p.restrictL (le_top : Ω ≤ ⊤) u = w := by
  let P (t : Set X) := ∃ (s : Set X) (u : W1p volume (⊤ : Opens X) 2),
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

/-- Functions represented by globally continuous functions are dense
for the full Sobolev norm, including the weak gradient component. -/
theorem dls_dense_continuous_w1p (hb : Bornology.IsBounded (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) :
    Dense {w : W1p volume Ω 2 | ∃ f : X → ℝ, Continuous f ∧
      (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] f} := by
  intro w
  obtain ⟨u,rfl⟩ := dls_w1p_extension hb h w
  let R : W1p volume (⊤ : Opens X) 2 →L[ℝ] W1p volume Ω 2 := W1p.restrictL le_top
  have hd := W1p.denseRange_ofTestFunctionₗ_top (by simp) u
  refine closure_mono ?_ (image_closure_subset_closure_image R.continuous
    (mem_image_of_mem R hd))
  rintro _ ⟨_,⟨φ,rfl⟩,rfl⟩
  refine ⟨φ,φ.contDiff.continuous,?_⟩
  rw [W1p.valueL_apply]
  refine (W1p.value_restrictL_ae le_top _).trans ?_
  rw [W1p.value_ofTestFunctionₗ]
  have hφ := testFunctionLp_apply_ae (mu := volume) 2 φ
  simp only [Opens.coe_top,Measure.restrict_univ] at hφ
  exact ae_restrict_of_ae hφ

end LeanGeometry.QValued
