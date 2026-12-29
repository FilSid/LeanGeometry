module

public import LeanGeometry.KahlerRicciFlow.ForcingTime
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import all LeanGeometry.KahlerRicciFlow.ForcingTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Closedness of the time derivative with zero initial trace

The function values have the uniform norm. The derivative takes its graph
norm on the entire chart cover. Closedness includes both time endpoints.
-/

public section
namespace KAWA
open Set Filter MeasureTheory LeanGeometry
open scoped Topology BoundedContinuousFunction ENNReal

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ}
local notation "G" => (chartForcing s e K α)
local notation "W" => ((X × ↥J) →ᵇ ℝ)
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)

private theorem time_primitive {u : W} {v : G}
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (x : X) :
    ((u (x,clip 0) = 0) ∧ ∀ t : ↥J, HasDerivWithinAt (fun r ↦ u (x,clip r))
      (v.val.1 (x,t)) J t.val) ↔
    ∀ t : ↥J, u (x,t) = ∫ r in (0 : ℝ)..t.val, v.val.1 (x,clip r) := by
  let a := fun r ↦ v.val.1 (x,clip r)
  have ha : Continuous a := (chartForcing_continuous_time hc hα v x).comp continuous_projIcc
  let g := fun t ↦ ∫ r in (0 : ℝ)..t, a r
  have hg (t : ℝ) : HasDerivAt g (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have hclip (t : ↥J) : clip t.val = t := projIcc_of_mem _ t.property
  constructor
  · rintro ⟨h0,hd⟩ t
    let f := fun r ↦ u (x,clip r)
    have hf : Continuous f := u.continuous.comp (continuous_const.prodMk continuous_projIcc)
    have he (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
        HasDerivWithinAt (f - g) 0 (Iio r) r := by
      have hd' := hd ⟨r,Ioc_subset_Icc_self hr⟩
      have hj : J ∈ 𝓝[<] r := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr.1),
          self_mem_nhdsWithin] with y hy hy' using ⟨le_of_lt hy, (le_of_lt hy').trans hr.2⟩
      have dh := hd'.mono_of_mem_nhdsWithin hj
      have hgr := hg r
      unfold a at hgr
      rw [projIcc_of_mem _ (Ioc_subset_Icc_self hr)] at hgr
      simpa only [sub_self] using dh.sub hgr.hasDerivWithinAt
    have hh := eq_of_left_zero (hf.sub (continuous_iff_continuousAt.mpr
      fun r ↦ (hg r).continuousAt)).continuousOn he t.property
    simp only [Pi.sub_apply,f,hclip t,h0,g,intervalIntegral.integral_same,sub_zero] at hh
    exact sub_eq_zero.mp hh
  · intro he
    have h (r : ℝ) (hr : r ∈ J) : u (x,clip r) = g r := by
      rw [projIcc_of_mem _ hr]
      exact he ⟨r,hr⟩
    refine ⟨(h 0 (left_mem_Icc.mpr zero_le_one)).trans (intervalIntegral.integral_same),?_⟩
    intro t
    have hd := hg t.val
    unfold a at hd
    rw [hclip] at hd
    exact hd.hasDerivWithinAt.congr h (h _ t.property)

/-- Sequential limit theorem for the closed cylinder with initial value zero.
Vanishing of the derivative at the initial face is not required. -/
theorem tendsto_chartForcing_deriv
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) {u : ℕ → W} {v : ℕ → G} {f : W} {g : G}
    (hu : Tendsto u atTop (𝓝 f)) (hv : Tendsto v atTop (𝓝 g))
    (h : ∀ k x, u k (x,clip 0) = 0 ∧ ∀ t : ↥J,
      HasDerivWithinAt (fun r ↦ u k (x,clip r)) ((v k).val.1 (x,t)) J t.val) :
    ∀ x, f (x,clip 0) = 0 ∧ ∀ t : ↥J,
      HasDerivWithinAt (fun r ↦ f (x,clip r)) (g.val.1 (x,t)) J t.val := by
  intro x
  apply (time_primitive hc hα x).mpr
  intro t
  have he (k : ℕ) := (time_primitive (u := u k) (v := v k) hc hα x).mp (h k x) t
  have ht : Tendsto (fun k ↦ u k (x,t)) atTop (𝓝 (f (x,t))) :=
    (BoundedContinuousFunction.evalCLM ℝ (x,t)).continuous.continuousAt.tendsto.comp hu
  simp_rw [he] at ht
  apply tendsto_nhds_unique ht
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ ‖g‖ + 1)
  · exact Eventually.of_forall fun k ↦ ((chartForcing_continuous_time hc hα (v k) x).comp
      continuous_projIcc).aestronglyMeasurable
  · filter_upwards [hv.norm.eventually (gt_mem_nhds (lt_add_one ‖g‖))] with k hk
    exact Eventually.of_forall fun r _ ↦
      (((holderGraph.norm_le_iff (v k) (norm_nonneg _)).mp le_rfl).1 (x,clip r)).trans
        (le_of_lt hk)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun r _ ↦ ?_
    exact (lp.lipschitzWith_one_eval ∞ (x,clip r)).continuous.continuousAt.tendsto.comp
      (continuousAt_subtype_val.tendsto.comp hv).fst_nhds

end KAWA
