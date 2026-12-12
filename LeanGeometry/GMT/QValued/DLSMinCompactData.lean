module

public import LeanGeometry.GMT.QValued.DLSEnergyDecayLocal
public import LeanGeometry.GMT.QValued.DLSWeakTrace
import LeanGeometry.GMT.QValued.DLSApproxDiffLocal
import LeanGeometry.GMT.QValued.DLSPoincareDomain
import LeanGeometry.GMT.QValued.DLSJoin

/-! # Dirichlet energies on arbitrary measurable parts of a domain

Weak convergence gives a uniform energy bound. We keep the least partial
derivatives on the ambient domain when measuring energy on smaller sets.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace Bornology
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
variable {Ω U : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
    {u : ℕ → Source m → Sym (Source n) Q}
    {b c : Fin m → Source m → ℝ} {A : Set (Source m)}
local notation "μΩ" => volume.restrict (Ω : Set X)

/-- Integral of a tuple of squared partial bounds on a set. -/
@[expose] def dlsEnergyOn (b : Fin m → X → ℝ) (A : Set X) : ℝ :=
  ∫ x in A, ∑ j, (b j x)^2

theorem dlsEnergyOn_nonneg (b : Fin m → X → ℝ) (A : Set X) : 0 ≤ dlsEnergyOn b A :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem IsSobolevBound.integrable_density (h : IsSobolevBound Ω 2 f b) :
    IntegrableOn (fun x => ∑ j, (b j x)^2) (Ω : Set X) :=
  integrable_finsetSum _ fun j _ => (h.1 j).1.integrable_sq

theorem IsSobolevBound.energy_mono (h : IsSobolevBound Ω 2 f b)
    (hs : A ⊆ (Ω : Set X)) : dlsEnergyOn b A ≤ dlsEnergyOn b Ω :=
  setIntegral_mono_set h.integrable_density (.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (Eventually.of_forall fun _ h => hs h)

theorem IsSobolevBound.energy_sdiff (h : IsSobolevBound Ω 2 f b)
    {B : Set X} (hA : MeasurableSet A) (hs : A ⊆ B) (hs' : B ⊆ (Ω : Set X)) :
    dlsEnergyOn b (B \ A) = dlsEnergyOn b B - dlsEnergyOn b A :=
  setIntegral_sdiff hA (h.integrable_density.mono_set hs') hs

theorem IsLeastSobolevBound.energy_subdomain (h : IsLeastSobolevBound Ω 2 f b)
    (hb : IsBounded (U : Set X)) (hs : U ≤ Ω) :
    HasDirichletEnergy U f (dlsEnergyOn b U) :=
  ⟨(h.1.memMetric one_le_two).mono (SetLike.coe_subset_coe.mpr hs),b,h.mono_bounded hb hs,rfl⟩

theorem dls_integral_sq_eq_eLpNorm {μ : Measure X} {v : X → ℝ} (h : MemLp v 2 μ) :
    (∫ x, v x ^ 2 ∂μ) = (eLpNorm v 2 μ).toReal ^ 2 := by
  rw [← Lp.norm_toLp v h,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,sq]

theorem IsSobolevBound.energy_eq_norm_sq (h : IsSobolevBound Ω 2 f b) :
    dlsEnergyOn b Ω = (eLpNorm (dlsGradientSize b) 2 μΩ).toReal ^ 2 := by
  rw [← dls_integral_sq_eq_eLpNorm h.memLp_gradientSize]
  simp only [dlsGradientSize,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),dlsEnergyOn]

theorem MemMetricSobolev.memLp_distance (hf : MemMetricSobolev Ω 2 f)
    (hg : MemMetricSobolev Ω 2 g) : MemLp (fun x => matchingDist (f x) (g x)) 2 μΩ := by
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let : ProperSpace Z := matching_properSpace
  let T := f 0
  refine ((hf.probe_memLp T).add (hg.probe_memLp T)).mono' ?_ ?_
  · exact (hf.2.1.dist hg.2.1).aestronglyMeasurable
  · filter_upwards with x
    change ‖dist (f x) (g x)‖ ≤ dist (f x) T + dist (g x) T
    rw [Real.norm_of_nonneg dist_nonneg,dist_comm (g x) T]
    exact dist_triangle _ _ _

theorem DLSWeakConvergence.metric_sq_tendsto (h : DLSWeakConvergence Ω 2 u f) :
    Tendsto (fun k => ∫ x in (Ω : Set X), matchingDist (u k x) (f x) ^ 2) atTop (𝓝 0) := by
  simp_rw [fun k => dls_integral_sq_eq_eLpNorm ((h.1 k).memLp_distance h.2.1)]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.2.2.1).pow 2

theorem DLSWeakConvergence.energy_bounds (h : DLSWeakConvergence Ω 2 u f) :
    ∃ (B : ℕ → Fin m → X → ℝ) (M : ℝ),
      (∀ k, IsLeastSobolevBound Ω 2 (u k) (B k)) ∧ ∀ k, dlsEnergyOn (B k) Ω ≤ M := by
  obtain ⟨C,hC⟩ := h.2.2.2
  choose B hB hc using hC
  refine ⟨B,(C:ℝ)^2,hB,fun k => ?_⟩
  rw [(hB k).1.energy_eq_norm_sq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    ((ENNReal.toReal_mono ENNReal.coe_ne_top (hc k)).trans_eq (ENNReal.coe_toReal C)) _

/-- Restrict DLS weak convergence to a bounded open subdomain. -/
theorem DLSWeakConvergence.mono_bounded (h : DLSWeakConvergence Ω 2 u f)
    (hb : IsBounded (U : Set X)) (hs : U ≤ Ω) : DLSWeakConvergence U 2 u f := by
  have hu := SetLike.coe_subset_coe.mpr hs
  have hl := Measure.restrict_mono hu (le_refl (volume : Measure X))
  refine ⟨fun k => (h.1 k).mono hu,h.2.1.mono hu,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2.1
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hl)
  obtain ⟨C,hC⟩ := h.2.2.2
  refine ⟨C,fun k => ?_⟩
  obtain ⟨b,hb',hc⟩ := hC k
  exact ⟨b,hb'.mono_bounded hb hs,(eLpNorm_mono_measure _ hl).trans hc⟩

end LeanGeometry.QValued
