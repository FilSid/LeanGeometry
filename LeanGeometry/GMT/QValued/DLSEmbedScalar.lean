module

public import LeanGeometry.GMT.QValued.DLSEmbedExtension
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.Trudinger
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Finite-exponent Sobolev estimates on bounded Lipschitz domains

The scalar estimate used in De Lellis–Spadaro Propositions 2.11(i–ii)
and 4.6. Extend the function to the whole space, then cut it off in
a larger ball and use the zero-boundary estimates there. No boundary
condition is placed on the original function.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology

variable {n : ℕ} {Ω : Opens (Source (n+1))} {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
local notation "X" => Source (n+1)

set_option maxHeartbeats 600000 in
private theorem scalar_cutoff_extension (hb : Bornology.IsBounded (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] :
    ∃ (V : Opens X) (C : ℝ), Ω ≤ V ∧ Bornology.IsBounded (V : Set X) ∧ 0 ≤ C ∧
      ∀ w : W1p volume Ω p, ∃ v : W1p volume V p, v ∈ w1p0Submodule volume V p ∧
        (W1p.value v : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] W1p.value w ∧
        ‖v‖ ≤ C * ‖w‖ := by
  obtain ⟨R,hR⟩ := hb.closure.subset_ball 0
  let V : Opens X := ⟨ball 0 R,isOpen_ball⟩
  have hs : (Ω : Set X) ⊆ V := subset_closure.trans hR
  obtain ⟨ψ,M,hψ,_,hone,_,ht,hM,hm,hg⟩ :=
    hb.isCompact_closure.exists_contDiff_cutoff_with_bounds V.isOpen hR
  let L : W1p volume (⊤ : Opens X) p →L[ℝ] W1p volume V p :=
    (W1p.restrictL le_top).comp
      (W1p.contDiffSMulL ψ hψ hM (fun x _ => hm x) (fun x _ => hg x))
  obtain ⟨C,hC,he⟩ := dls_w1p_extension_bound (p := p) hb h
  refine ⟨V,‖L‖ * C,hs,isBounded_ball,by positivity,fun w => ?_⟩
  obtain ⟨u,hu,hu'⟩ := he w
  refine ⟨L u,?_,?_,(L.le_opNorm u).trans ?_⟩
  · simp only [L,ContinuousLinearMap.comp_apply,W1p.contDiffSMulL_apply]
    exact W1p.restrictL_contDiffSMul_mem_w1p0Submodule ENNReal.coe_ne_top hψ hM _ _ ht u
  · simp only [L,ContinuousLinearMap.comp_apply,W1p.contDiffSMulL_apply]
    have hp := W1p.value_contDiffSMul_ae hψ hM (fun x _ => hm x) (fun x _ => hg x) u
    simp only [Opens.coe_top,Measure.restrict_univ] at hp
    have hre := ae_restrict_of_ae_restrict_of_subset hs (W1p.value_restrictL_ae (le_top : V ≤ ⊤)
      (W1p.contDiffSMul ψ hψ hM (fun x _ => hm x) (fun x _ => hg x) u))
    filter_upwards [hre,ae_restrict_of_ae hp,ae_restrict_mem Ω.isOpen.measurableSet,hu]
      with x heq hx hxo hx'
    have hψx : ψ x = 1 := show x ∈ ψ ⁻¹' ({1} : Set ℝ) from
      interior_subset (hone (subset_closure hxo))
    rw [heq,hx,hψx,one_smul,hx']
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu' (norm_nonneg _)

private theorem zero_extension_bound {V : Opens X} (hb : Bornology.IsBounded (V : Set X))
    (hp : p ≤ ↑(n+1 : ℕ)) (hq : p ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ v : W1p volume V p, v ∈ w1p0Submodule volume V p →
      eLpNorm (W1p.value v : X → ℝ) q (volume.restrict (V : Set X)) ≤ K * ‖W1p.gradient v‖ₑ := by
  have hf : Module.finrank ℝ X = n+1 := by simp [Source]
  rcases hp.eq_or_lt with he|hlt
  · have he' : (p : ℝ≥0∞) = Module.finrank ℝ X := by rw [he,hf,ENNReal.coe_natCast]
    have hq' : (Module.finrank ℝ X : ℝ≥0) ≤ q := by rwa [hf,← he]
    have hqpos : 0 ≤ (q : ℝ)⁻¹ := by positivity
    refine ⟨_,?_,fun v hv => W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient
      he' hb.measure_lt_top.ne hq' hv⟩
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hqpos hb.measure_lt_top.ne)
  · have hp' : (p : ℝ≥0∞) < Module.finrank ℝ X := by
      rw [hf,← ENNReal.coe_natCast,ENNReal.coe_lt_coe]
      exact hlt
    refine ⟨_,?_,fun v hv => W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded
      hp' (by simpa only [hf,ENNReal.coe_toReal] using hsub) hb hv⟩
    exact ENNReal.coe_ne_top

/-- The full scalar Sobolev embedding on a bounded Lipschitz domain, with
1 ≤ p ≤ m and finite q satisfying 1/q ≥ 1/p - 1/m. Includes the endpoint
q = mp/(m-p) for p < m and every finite q in the critical case p = m. -/
theorem dls_scalar_embedding (hb : Bornology.IsBounded (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) (hp : p ≤ ↑(n+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W1p volume Ω p,
      MemLp (W1p.value w : X → ℝ) q (volume.restrict (Ω : Set X)) ∧
      (eLpNorm (W1p.value w : X → ℝ) q (volume.restrict (Ω : Set X))).toReal ≤ C * ‖w‖ := by
  let μ := volume.restrict (Ω : Set X)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  rcases le_total q p with hqp | hpq
  · have hle : (q : ℝ≥0∞) ≤ p := ENNReal.coe_le_coe.mpr hqp
    let d := 1/(q : ℝ≥0∞).toReal - 1/(p : ℝ≥0∞).toReal
    have hd : 0 ≤ d := sub_nonneg.mpr (one_div_le_one_div_of_le
      (ENNReal.toReal_pos (by exact_mod_cast (zero_lt_one.trans_le hq).ne') ENNReal.coe_ne_top)
      (ENNReal.toReal_mono ENNReal.coe_ne_top hle))
    have ht : μ univ ^ d ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hd (measure_ne_top _ _)
    refine ⟨(μ univ ^ d).toReal,ENNReal.toReal_nonneg,fun w =>
      ⟨(Lp.memLp (W1p.value w)).mono_exponent hle,?_⟩⟩
    have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle
      (Lp.aestronglyMeasurable (W1p.value w))
    have hb' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (Lp.memLp (W1p.value w)).eLpNorm_ne_top ht) he
    rw [ENNReal.toReal_mul,← Lp.norm_def,mul_comm] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_left (W1p.norm_value_le w) ENNReal.toReal_nonneg)
  obtain ⟨V,M,hV,hbV,hM,he⟩ := scalar_cutoff_extension hb h p
  obtain ⟨K,hK,hk⟩ := zero_extension_bound hbV hp hpq hsub
  refine ⟨K.toReal * M,by positivity,fun w => ?_⟩
  obtain ⟨v,hv,heq,hv'⟩ := he w
  have hbound : eLpNorm (W1p.value w : X → ℝ) q μ ≤ K * ‖W1p.gradient v‖ₑ := by
    rw [← eLpNorm_congr_ae heq]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume
      (show (Ω : Set X) ⊆ V from hV))).trans (hk v hv)
  have htop : K * ‖W1p.gradient v‖ₑ ≠ ∞ := ENNReal.mul_ne_top hK eNorm_ne_top
  refine ⟨hbound.trans_lt (lt_top_iff_ne_top.mpr htop),?_⟩
  apply le_trans (ENNReal.toReal_mono htop hbound)
  rw [ENNReal.toReal_mul,toReal_eNorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((W1p.norm_gradient_le v).trans hv') ENNReal.toReal_nonneg

end LeanGeometry.QValued
