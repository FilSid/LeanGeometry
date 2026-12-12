module

public import LeanGeometry.GMT.QValued.DLSProbeSobolev
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Localization
import Mathlib.Tactic.Ring

/-! # Localization of the zero-trace condition

For the scalar kernel step in De Lellis–Spadaro, Theorem 0.8, a cutoff
supported where two open sets agree transfers Sobolev functions between
the domains. It preserves approximation by smooth test functions.
A compactness argument then assembles the local conditions on a bounded
domain without imposing any regularity on its boundary.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set
open scoped ContDiff Distributions Topology

variable {m : ℕ} {Ω V : Opens (Source m)} {s : Set (Source m)} {ψ : Source m → ℝ}

private theorem exists_cutoff_transfer
    (he : ∀ x ∈ tsupport ψ, x ∈ Ω ↔ x ∈ V) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ L : W1p volume Ω 2 →L[ℝ] W1p volume V 2,
      ∀ w, (W1p.valueL (L w) : Source m → ℝ) =ᵐ[volume.restrict (V : Set (Source m))]
        (fun x => ψ x * W1p.valueL w x) := by
  let U := Ω ⊓ V
  have hΩ : U ≤ Ω := inf_le_left
  have hV : U ≤ V := inf_le_right
  have hsub : (V : Set (Source m)) ∩ tsupport ψ ⊆ U :=
    fun x hx => ⟨(he x hx.2).mpr hx.1,hx.1⟩
  obtain ⟨M,hM,hb,hg⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hc
  let A : W1p volume U 2 →L[ℝ] W1p volume V 2 :=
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

private theorem transfer_zero_trace
    (he : ∀ x ∈ tsupport ψ, x ∈ Ω ↔ x ∈ V) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {w : W1p volume Ω 2} (hw : w ∈ w1p0Submodule volume Ω 2) :
    HasZeroProbeTrace V (fun x => ψ x * W1p.valueL w x) := by
  obtain ⟨L,hL⟩ := exists_cutoff_transfer he hψ hc
  have hclosed : IsClosed {u | L u ∈ w1p0Submodule volume V 2} :=
    (w1p0Submodule volume V 2).isClosed.preimage L.continuous
  have htest (φ : 𝓓(Ω, ℝ)) : L (W1p.ofTestFunctionₗ volume Ω 2 φ) ∈ w1p0Submodule volume V 2 := by
    have hsub : tsupport (ψ * (φ : Source m → ℝ)) ⊆ V := fun x hx =>
      (he x (tsupport_mul_subset_left hx)).mp (φ.tsupport_subset (tsupport_mul_subset_right hx))
    let θ : 𝓓(V, ℝ) := ⟨ψ * (φ : Source m → ℝ), hψ.mul φ.contDiff, φ.hasCompactSupport.mul_left, hsub⟩
    have hθ : (θ : Source m → ℝ) = ψ * (φ : Source m → ℝ) := TestFunction.coe_mk
    suffices L (W1p.ofTestFunctionₗ volume Ω 2 φ) = W1p.ofTestFunctionₗ volume V 2 θ by
      rw [this]
      exact W1p.ofTestFunctionₗ_mem_w1p0Submodule _
    apply W1p.ext_value
    apply Lp.ext
    rw [← W1p.valueL_apply,W1p.value_ofTestFunctionₗ]
    have hφ := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
      (testFunctionLp_apply_ae (mu := volume) 2 φ)
    filter_upwards [hL (W1p.ofTestFunctionₗ volume Ω 2 φ),
      testFunctionLp_apply_ae (mu := volume) 2 θ, ae_restrict_of_ae hφ,
      ae_restrict_mem V.isOpen.measurableSet] with x hx ht hφx hxv
    rw [hx,ht,hθ,Pi.mul_apply,W1p.valueL_apply,W1p.value_ofTestFunctionₗ]
    by_cases h : x ∈ tsupport ψ
    · rw [hφx ((he x h).mpr hxv)]
    · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]
  have hm : L w ∈ w1p0Submodule volume V 2 := w1p0Submodule_subset_of_isClosed hclosed htest hw
  refine ⟨⟨L w,hm⟩,?_⟩
  rw [W1p0.valueL_apply]
  simpa only [W1p.valueL_apply] using hL w

/-- Transfer the localized value to a second domain agreeing on the
cutoff patch. Zero trace on the second domain implies zero trace for
the same localized value on the first domain. -/
theorem dls_trace_localize (hs : IsOpen s) (he : ∀ x ∈ s, x ∈ Ω ↔ x ∈ V)
    (w : W1p volume Ω 2) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ s) :
    ∃ v : W1p volume V 2,
      (W1p.valueL v : Source m → ℝ) =ᵐ[volume.restrict (V : Set (Source m))]
        (fun x => ψ x * W1p.valueL w x) ∧
      (v ∈ w1p0Submodule volume V 2 → HasZeroProbeTrace Ω (fun x => ψ x * W1p.valueL w x)) := by
  obtain ⟨L,hL⟩ := exists_cutoff_transfer (fun x hx => he x (ht hx)) hψ hc
  refine ⟨L w,hL w,fun hw => ?_⟩
  obtain ⟨χ,hχ,_,hχone,hχc,hχs⟩ := (show IsCompact (tsupport ψ) from hc).exists_contDiff_cutoff hs ht
  obtain ⟨u,hu⟩ := transfer_zero_trace (fun x hx => (he x (hχs hx)).symm) hχ hχc hw
  refine ⟨u,hu.trans ?_⟩
  have hv := (ae_restrict_iff' V.isOpen.measurableSet).mp (hL w)
  filter_upwards [ae_restrict_of_ae hv,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  by_cases h : x ∈ tsupport χ
  · rw [hx ((he x (hχs h)).mp hxΩ)]
    by_cases h' : x ∈ tsupport ψ
    · have hone : χ x = 1 := show x ∈ χ ⁻¹' ({1} : Set ℝ) from interior_subset (hχone h')
      rw [hone,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport h',zero_mul,mul_zero]
  · have h' : x ∉ tsupport ψ := by
      intro hx'
      have hone : χ x = 1 := show x ∈ χ ⁻¹' ({1} : Set ℝ) from interior_subset (hχone hx')
      exact one_ne_zero (hone.symm.trans (image_eq_zero_of_notMem_tsupport h))
    rw [image_eq_zero_of_notMem_tsupport h,image_eq_zero_of_notMem_tsupport h',zero_mul,zero_mul]

private theorem local_zero_near_closure (w : W1p volume Ω 2)
    (hloc : ∀ y ∈ frontier (Ω : Set (Source m)), ∃ s : Set (Source m), IsOpen s ∧ y ∈ s ∧
      ∀ ψ : Source m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ s →
        HasZeroProbeTrace Ω (fun x => ψ x * W1p.valueL w x))
    (y : Source m) (hy : y ∈ closure (Ω : Set (Source m))) :
    ∃ s : Set (Source m), IsOpen s ∧ y ∈ s ∧
      ∀ ψ : Source m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ s →
        HasZeroProbeTrace Ω (fun x => ψ x * W1p.valueL w x) := by
  by_cases h : y ∈ Ω
  · refine ⟨Ω,Ω.isOpen,h,fun ψ hψ hc ht => ?_⟩
    obtain ⟨M,hM,hb,hg⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hc
    have hz := W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp)
      hψ hM (fun x _ => hb x) (fun x _ => hg x) hc ht w
    refine ⟨⟨_,hz⟩,?_⟩
    rw [W1p0.valueL_apply]
    simpa only [Filter.EventuallyEq,W1p.valueL_apply,smul_eq_mul] using
      W1p.value_contDiffSMul_ae hψ hM (fun x _ => hb x) (fun x _ => hg x) w
  · exact hloc y ⟨hy,fun hx => h (interior_subset hx)⟩

/-- Local zero-trace conditions on arbitrary boundary patches imply
global approximation by test functions. The gluing cutoff for a union
is φ + (1 − φ) θ, which is one wherever either factor is one. -/
theorem dls_trace_globalize (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (w : W1p volume Ω 2)
    (hloc : ∀ y ∈ frontier (Ω : Set (Source m)), ∃ s : Set (Source m), IsOpen s ∧ y ∈ s ∧
      ∀ ψ : Source m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ s →
        HasZeroProbeTrace Ω (fun x => ψ x * W1p.valueL w x)) :
    w ∈ w1p0Submodule volume Ω 2 := by
  let P (t : Set (Source m)) := ∃ φ : Source m → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ∈ t, φ x = 1) ∧
    ∀ χ : Source m → ℝ, ContDiff ℝ ∞ χ →
      HasZeroProbeTrace Ω (fun x => (χ x * φ x) * W1p.valueL w x)
  have he : P ∅ := by
    refine ⟨fun _ => 0,contDiff_const,by simp,fun χ _ => ⟨0,?_⟩⟩
    rw [map_zero]
    simpa only [mul_zero,zero_mul,Pi.zero_def] using
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Source m)))
  have hm : ∀ ⦃s t⦄, s ⊆ t → P t → P s := by
    rintro s t h ⟨φ,hφ,hφt,hp⟩
    exact ⟨φ,hφ,fun x hx => hφt x (h hx),hp⟩
  have hu : ∀ ⦃s t⦄, P s → P t → P (s ∪ t) := by
    rintro s t ⟨φ,hφ,hφs,hp⟩ ⟨θ,hθ,hθt,hq⟩
    refine ⟨fun x => φ x + (1 - φ x) * θ x,hφ.add ((contDiff_const.sub hφ).mul hθ),?_,?_⟩
    · rintro x (hx | hx)
      · simp only [hφs x hx,sub_self,zero_mul,add_zero]
      · simp only [hθt x hx,mul_one]
        ring
    · intro χ hχ
      obtain ⟨a,ha⟩ := hp χ hχ
      obtain ⟨b,hb'⟩ := hq (fun x => χ x * (1 - φ x)) (hχ.mul (contDiff_const.sub hφ))
      refine ⟨a + b,?_⟩
      rw [map_add]
      filter_upwards [Lp.coeFn_add (W1p0.valueL a) (W1p0.valueL b),ha,hb'] with x hx hax hbx
      rw [hx,Pi.add_apply,hax,hbx]
      ring
  have hn : ∀ y ∈ closure (Ω : Set (Source m)), ∃ t ∈ 𝓝[closure (Ω : Set (Source m))] y, P t := by
    intro y hy
    obtain ⟨s,hs,hys,hsψ⟩ := local_zero_near_closure w hloc y hy
    obtain ⟨φ,hφ,_,hφone,hc,ht⟩ :=
      isCompact_singleton.exists_contDiff_cutoff hs (singleton_subset_iff.mpr hys)
    refine ⟨interior (φ ⁻¹' {1}),mem_nhdsWithin_of_mem_nhds
      (isOpen_interior.mem_nhds (hφone (mem_singleton y))),φ,hφ,?_,?_⟩
    · intro x hx
      exact (show x ∈ φ ⁻¹' ({1} : Set ℝ) from interior_subset hx)
    · intro χ hχ
      exact hsψ (χ * φ) (hχ.mul hφ) hc.mul_left (tsupport_mul_subset_right.trans ht)
  obtain ⟨φ,_,hφ,hχ⟩ := hb.isCompact_closure.induction_on (p := P) he hm hu hn
  apply (hasZeroProbeTrace_iff_mem (w := w) EventuallyEq.rfl).mp
  obtain ⟨u,hu'⟩ := hχ (fun _ => 1) contDiff_const
  refine ⟨u,hu'.trans ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [hφ x (subset_closure hx),one_mul,one_mul]

end LeanGeometry.QValued
