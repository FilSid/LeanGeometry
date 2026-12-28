module

public import LeanGeometry.Geometry.Kahler.FiberDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Local density representatives in the volume rigidity argument

The Radon–Nikodým representatives in local L¹ convergence need not
depend smoothly on time. Transfer the limit and the lower bound at each
fixed time to the representatives with log-concave orbits. Compact
exhaustion takes place inside the open base.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {E : Type*} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
  [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The log-concave density family equals its positive local L¹ limit
as measures. Agreement with the approximating representatives is
needed only at each fixed nonnegative time. -/
theorem withDensity_eq_of_local_concavity {B : Set E} (hB : IsOpen B)
    {μ : Measure E} [SigmaFinite μ] (hsupp : ∀ᵐ y ∂μ, y ∈ B)
    {ρ f : ℝ → E → ℝ} {g : E → ℝ}
    (hρ : ∀ s ≥ 0, AEMeasurable (ρ s) μ)
    (hf : ∀ s ≥ 0, AEMeasurable (f s) μ) (hg : AEMeasurable g μ)
    (he : ∀ s ≥ 0, μ.withDensity (fun y ↦ ENNReal.ofReal (ρ s y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (f s y)))
    (hp : ∀ᵐ y ∂μ, 0 < g y) (hle : ∀ s ≥ 0, g ≤ᵐ[μ] f s)
    (hc : ∀ᵐ y ∂μ, ConcaveOn ℝ (Ici 0) (fun s ↦ Real.log (ρ s y)))
    (hlim : ∀ K : Set E, IsCompact K → K ⊆ B →
      Tendsto (fun s ↦ eLpNorm (f s - g) 1 (μ.restrict K)) atTop (𝓝 0))
    {s : ℝ} (hs : 0 ≤ s) :
    μ.withDensity (fun y ↦ ENNReal.ofReal (ρ s y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
  have heq (t : ℝ) (ht : 0 ≤ t) : f t =ᵐ[μ] ρ t := by
    have h := (withDensity_eq_iff_of_sigmaFinite (hρ t ht).ennreal_ofReal
      (hf t ht).ennreal_ofReal).mp (he t ht)
    filter_upwards [h,hp,hle t ht] with y hy hy₀ hy'
    have hpos := hy₀.trans_le hy'
    have hρ₀ := ENNReal.ofReal_pos.mp (hy.symm ▸ ENNReal.ofReal_pos.mpr hpos)
    exact (ENNReal.ofReal_eq_ofReal_iff hpos.le hρ₀.le).mp hy.symm
  have hle' (t : ℝ) (ht : 0 ≤ t) : g ≤ᵐ[μ] ρ t :=
    (hle t ht).trans_eq (heq t ht)
  have hlocal (K : Set E) (hk : IsCompact K) (hkB : K ⊆ B) :
      (fun y ↦ ENNReal.ofReal (ρ s y)) =ᵐ[μ.restrict K] (fun y ↦ ENNReal.ofReal (g y)) := by
    apply (withDensity_eq_iff_of_sigmaFinite
      (hρ s hs).restrict.ennreal_ofReal hg.restrict.ennreal_ofReal).mp
    refine withDensity_eq_of_log_concave_of_tendsto (fun t ht ↦ (hρ t ht).restrict)
      hg.restrict (ae_restrict_of_ae hp) (fun t ht ↦ ae_restrict_of_ae (hle' t ht))
      (ae_restrict_of_ae hc) ?_ hs
    intro L hl
    rw [Measure.restrict_restrict hl.measurableSet]
    refine (hlim (L ∩ K) (hl.inter hk) (inter_subset_right.trans hkB)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact eLpNorm_congr_ae (ae_restrict_of_ae ((heq t ht).sub (EventuallyEq.rfl)))
  have : LocallyCompactSpace B := hB.locallyCompactSpace
  let K := fun n ↦ Subtype.val '' compactCovering B n
  have hK : ⋃ n, K n = B := by
    simp only [K,← image_iUnion,iUnion_compactCovering,image_univ,Subtype.range_coe]
  apply withDensity_congr_ae
  rw [← Measure.restrict_eq_self_of_ae_mem hsupp,← hK]
  exact (ae_restrict_iUnion_iff _ _).mpr fun n ↦ hlocal _
    ((isCompact_compactCovering B n).image continuous_subtype_val)
    (fun _ hx ↦ by obtain ⟨x,_,rfl⟩ := hx; exact x.property)

end LeanGeometry.Kahler
