module

public import LeanGeometry.KahlerRicciFlow.ChartForcing
import LeanGeometry.Analysis.PDE.ParabolicComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# The time derivative at the initial face

The time component of the linearization has values on the entire closed
cylinder. Left derivatives for positive times determine its endpoint
values, including the right derivative at zero.
-/

public section
namespace KAWA

open Set Filter LeanGeometry
open scoped Topology

local notation "J" => Icc (0 : ℝ) 1

private theorem eq_of_left_zero {f : ℝ → ℝ} (hc : ContinuousOn f J)
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt f 0 (Iio t) t) {t : ℝ} (ht : t ∈ J) :
    f t = f 0 := by
  have h {g : ℝ → ℝ} (hg : ContinuousOn g J)
      (h : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt g 0 (Iio r) r) : g t ≤ g 0 :=
    parabolic_maximum (f := fun p : Unit × ℝ ↦ g p.2)
      (hg.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)) (fun _ ↦ le_rfl)
      (fun r hr _ _ ↦ ⟨0,h r hr,le_rfl⟩) () ht
  exact le_antisymm (h hc hd) (neg_le_neg_iff.mp
    (h hc.neg fun r hr ↦ by simpa only [neg_zero] using (hd r hr).neg))

private theorem upgrade_left_deriv {f : ℝ → ℝ} {v : ↥J → ℝ}
    (hf : ContinuousOn f J) (hv : Continuous v)
    (hd : ∀ t : ↥J, 0 < t.val → HasDerivWithinAt f (v t) (Iio t.val) t.val)
    (t : ↥J) : HasDerivWithinAt f (v t) J t.val := by
  let a := fun r ↦ v (projIcc 0 1 zero_le_one r)
  have ha : Continuous a := hv.comp continuous_projIcc
  let g := fun r ↦ ∫ y in (0 : ℝ)..r, a y
  have hg (r : ℝ) : HasDerivAt g (a r) r :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have he (r : ℝ) (hr : r ∈ J) : a r = v ⟨r,hr⟩ := by
    unfold a
    rw [projIcc_of_mem _ hr]
  have hc : ContinuousOn (f - g) J :=
    hf.sub (continuous_iff_continuousAt.mpr fun r ↦ (hg r).continuousAt).continuousOn
  have hz (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      HasDerivWithinAt (f - g) 0 (Iio r) r := by
    have hd' := hd ⟨r,Ioc_subset_Icc_self hr⟩ hr.1
    rw [← he r (Ioc_subset_Icc_self hr)] at hd'
    simpa only [sub_self] using hd'.sub (hg r).hasDerivWithinAt
  have heq (r : ℝ) (hr : r ∈ J) : f r = (f - g) 0 + g r :=
    sub_eq_iff_eq_add.mp (eq_of_left_zero hc hz hr)
  rw [← show a t.val = v t from he _ t.property]
  exact (((hg t.val).const_add ((f - g) 0)).hasDerivWithinAt).congr heq (heq _ t.property)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ}

/-- Every forcing in the coordinate graph is continuous in time, up to
both endpoints. Only the temporal part of the graph norm enters. -/
theorem chartForcing_continuous_time
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (u : ↥(chartForcing s e K α)) (x : X) :
    Continuous (fun t : ↥J ↦ u.val.1 (x,t)) := by
  obtain ⟨i,hi,hx,hz⟩ := hc x
  let p : ↥J → ↥(J ×ˢ K i) := fun t ↦ ⟨(t.val,(e i).val x),t.property,interior_subset hz⟩
  have hb := ((holderGraph.norm_le_iff u (norm_nonneg u)).mp le_rfl).2
  have ha : 0 < α / 2 := half_pos hα
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun r : ↥J ↦ ‖u‖ * |r.val - t.val| ^ (α/2)) (𝓝 t) (𝓝 0) := by
    have c : Continuous (fun r : ↥J ↦ ‖u‖ * |r.val - t.val| ^ (α/2)) :=
      continuous_const.mul ((Real.continuous_rpow_const ha.le).comp
        (continuous_subtype_val.sub continuous_const).abs)
    simpa only [sub_self,abs_zero,Real.zero_rpow ha.ne',mul_zero] using c.tendsto t
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hlim
  by_cases he : r.val = t.val
  · rw [Subtype.ext he]
    simp [Real.zero_rpow ha.ne']
  have h := hb ⟨⟨i,hi⟩,p r,p t⟩
  dsimp only [p] at h
  rw [(e i).val.left_inv hx,dist_self,zero_pow (by decide : 2 ≠ 0),zero_add,norm_div,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr he)) _)).mp h

/-- A continuous potential with the prescribed positive-time left
derivative in the chart forcing space has the prescribed derivative on
the closed interval, in particular the initial right derivative. -/
theorem chartForcing_hasDerivWithinAt
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (u : ↥(chartForcing s e K α)) (x : X)
    {f : ℝ → ℝ} (hf : ContinuousOn f J)
    (hd : ∀ t : ↥J, 0 < t.val → HasDerivWithinAt f (u.val.1 (x,t)) (Iio t.val) t.val)
    (t : ↥J) : HasDerivWithinAt f (u.val.1 (x,t)) J t.val :=
  upgrade_left_deriv hf (chartForcing_continuous_time hc hα u x) hd t

end KAWA
