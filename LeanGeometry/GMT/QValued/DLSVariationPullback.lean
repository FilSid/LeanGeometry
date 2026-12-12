module

public import LeanGeometry.GMT.QValued.DLSVariationIntegrable
public import LeanGeometry.GMT.QValued.DLSApproxDiffChange
import LeanGeometry.GMT.QValued.DLSLipschitzTest
import LeanGeometry.GMT.QValued.DLSProbeGradient
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-! # Sobolev pullback on Euclidean domains for the inner variation -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- Pullback in the intrinsic Sobolev class with a uniform Jacobian
lower bound. Use the same operator norm bound for every scalar test. -/
theorem MemMetricSobolev.dls_pullback (hb : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) {Φ : Source m → Source m} {B c : ℝ}
    (hΦ : Differentiable ℝ Φ) (hi : Function.Injective Φ)
    (hm : MapsTo Φ (Ω : Set (Source m)) Ω) (hB : 0 ≤ B)
    (hL : ∀ x ∈ (Ω : Set (Source m)), ‖fderiv ℝ Φ x‖ ≤ B) (hc : 0 < c)
    (hdet : ∀ x ∈ (Ω : Set (Source m)), c ≤ |(fderiv ℝ Φ x).det|) :
    MemMetricSobolev Ω 2 (f ∘ Φ) ∧ QuasiMeasurePreserving Φ μΩ μΩ := by
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn volume Ω.isOpen
    hΦ.differentiableOn hi.injOn hm hc hdet
  have hq : QuasiMeasurePreserving Φ μΩ μΩ :=
    ⟨hΦ.continuous.measurable,Measure.absolutelyContinuous_of_le_smul hmap⟩
  have ht : (ENNReal.ofReal c)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  obtain ⟨b,hb',hnn,hprobe⟩ := (dls_proposition_4_1 hb hf.1).mp hf
  have hmem : MemLp (b ∘ Φ) 2 μΩ := by
    exact (eLpNorm_comp_le_of_map_le_smul hq.measurable.aemeasurable hmap
      hb'.aestronglyMeasurable 2).trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ht) hb'.eLpNorm_lt_top)
  refine ⟨(dls_proposition_4_1 hb hf.1).mpr ⟨_,hmem.const_mul B,?_,?_⟩,hq⟩
  · filter_upwards [hq.ae hnn] with x hx using mul_nonneg hB hx
  intro φ K hφ
  obtain ⟨hu,V,hV,hD,hle⟩ := hprobe φ K hφ
  obtain ⟨w,hw,hw'⟩ := dls_w1p_of_weak_partials hu (g := fun j x => V x j)
    (fun j => hV.continuousLinearMap_comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) j)) hD
  have hww : (W1p.gradient w : Source m → Source m) =ᵐ[μΩ] V := by
    filter_upwards [ae_all_iff.mpr hw'] with x hx using PiLp.ext hx
  let w' := W1p.compL Φ ENNReal.ofNat_ne_top hΦ.differentiableOn hi.injOn hm hL hc hdet w
  have he : (W1p.value w' : Source m → ℝ) =ᵐ[μΩ] fun x => φ ((f ∘ Φ) x) := by
    rw [W1p.valueL_apply] at hw
    exact (W1p.value_compL_ae Φ ENNReal.ofNat_ne_top hΦ.differentiableOn hi.injOn hm
      hL hc hdet w).trans (hq.ae hw)
  refine ⟨(Lp.memLp _).ae_eq he,W1p.gradient w',Lp.memLp _,dls_weakPartial_of_w1p w' he,?_⟩
  filter_upwards [W1p.gradient_compL_ae Φ ENNReal.ofNat_ne_top hΦ.differentiableOn
    hi.injOn hm hL hc hdet w,hq.ae hww,hq.ae hle,ae_restrict_mem Ω.isOpen.measurableSet]
    with x hx hv hle' hxΩ
  change ‖W1p.gradient w' x‖ ≤ K * (B * b (Φ x))
  rw [hx,hv,mul_left_comm]
  refine ((fderiv ℝ Φ x).adjoint.le_opNorm _).trans (mul_le_mul ?_ hle' (norm_nonneg _) hB)
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact hL x hxΩ

end LeanGeometry.QValued
