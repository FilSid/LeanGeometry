module

public import LeanGeometry.Bridges.Kahler.WeakLevi
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import LeanGeometry.Bridges.Kahler.WeakLeviIBP
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak limits of complex line pairings

Local uniform convergence of the potentials and a local bound for their
Levi forms suffice to pass the integration by parts formula to the
pointwise limit of the line pairings.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory TopologicalSpace Set
open scoped Distributions Topology

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))}

private theorem tendsto_integral_test_mul {F : ℝ → E → ℝ} {f M φ : E → ℝ}
    (hc : ∀ t, ContinuousOn (F t) U) (hm : ContinuousOn M U)
    (hi : ∀ g : E → ℝ, ContinuousOn g U → Integrable (fun x ↦ φ x * g x))
    (hz : ∀ x, x ∉ U → φ x = 0)
    (hb : ∀ᶠ t in atTop, ∀ x, x ∈ U → φ x ≠ 0 → |F t x| ≤ M x)
    (ht : ∀ x, x ∈ U → Tendsto (fun t ↦ F t x) atTop (𝓝 (f x))) :
    Tendsto (fun t ↦ ∫ x, φ x * F t x) atTop (𝓝 (∫ x, φ x * f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖φ x * M x‖)
    (Eventually.of_forall fun t ↦ (hi _ (hc t)).1) ?_ (hi _ hm).norm ?_
  · filter_upwards [hb] with t h
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ U
    · by_cases hφ : φ x = 0
      · simp [hφ]
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((h x hx hφ).trans (le_abs_self _)) (abs_nonneg _)
    simp [hz x hx]
  refine Eventually.of_forall fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact (ht x hx).const_mul _
  simp only [hz x hx, zero_mul]
  exact tendsto_const_nhds

private theorem weakLevi_test_support (η : 𝓓(U, ℝ)) (v : E) {x : E}
    (hx : weakLevi η v x ≠ 0) : x ∈ tsupport η := by
  by_contra hn
  have h (u : E) : fderiv ℝ (fun y ↦ fderiv ℝ (η : E → ℝ) y u) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun hy ↦ hn (tsupport_fderiv_apply_subset ℝ u hy))
  simp [weakLevi, h] at hx

/-- A dominated pointwise limit of the complex Hessians along one fixed
line represents the corresponding distributional second derivative of
the locally uniform limit. No continuity of the limiting coefficient is
required. -/
theorem integral_weakLevi_mul_eq_of_tendsto {F : ℝ → E → ℝ} {f H M : E → ℝ}
    (v : E) (hd : ∀ t, ContDiffOn ℝ 2 (F t) U) (hf : TendstoLocallyUniformlyOn F f atTop U)
    (hm : ContinuousOn M U)
    (hb : ∀ᶠ t in atTop, ∀ x, x ∈ U → |weakLevi (F t) v x| ≤ M x)
    (ht : ∀ x, x ∈ U → Tendsto (fun t ↦ weakLevi (F t) v x) atTop (𝓝 (H x))) :
    LocallyIntegrableOn H U volume ∧ ∀ η : 𝓓(U, ℝ),
      (∫ x, weakLevi η v x * f x) = ∫ x, η x * H x := by
  have hW (t : ℝ) : ContinuousOn (weakLevi (F t) v) U := continuousOn_weakLevi (hd t) v
  constructor
  · rw [locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
    intro K hK hk
    have ha : AEStronglyMeasurable H (volume.restrict K) :=
      aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ)
        (f := fun t ↦ weakLevi (F t) v)
        (fun t ↦ ((hW t).mono hK).aestronglyMeasurable hk.measurableSet)
        ((ae_restrict_mem hk.measurableSet).mono fun x hx ↦ ht x (hK hx))
    refine Integrable.mono' ((hm.mono hK).integrableOn_compact hk) ha ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (ht x (hK hx)).abs (hb.mono fun _ h ↦ h x (hK hx))
  intro η
  have hfc := hf.continuousOn (Eventually.of_forall fun t ↦ (hd t).continuousOn).frequently
  have hM : ContinuousOn (fun x ↦ |f x| + 1) U := hfc.abs.add continuousOn_const
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    η.hasCompactSupport).mp (hf.mono η.tsupport_subset)
  have hbound : ∀ᶠ t in atTop, ∀ x, x ∈ U → weakLevi η v x ≠ 0 → |F t x| ≤ |f x| + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with t h
    intro x _ hx
    have he := h x (weakLevi_test_support η v hx)
    rw [dist_comm,Real.dist_eq] at he
    calc
      |F t x| = |f x + (F t x - f x)| := by rw [add_sub_cancel]
      _ ≤ |f x| + |F t x - f x| := abs_add_le _ _
      _ ≤ |f x| + 1 := add_le_add_right he.le _
  have hl := tendsto_integral_test_mul (φ := weakLevi η v) (fun t ↦ (hd t).continuousOn)
    hM (fun _ hg ↦ integrable_weakLevi_test_mul
      (hg.locallyIntegrableOn U.isOpen.measurableSet) η v)
    (fun _ hx ↦ weakLevi_test_zero_of_notMem η v hx) hbound (fun _ hx ↦ hf.tendsto_at hx)
  have hr := tendsto_integral_test_mul (φ := η) hW hm
    (fun _ hg ↦ η.integrable_smul (hg.locallyIntegrableOn U.isOpen.measurableSet))
    (fun _ hx ↦ η.zero_on_compl hx) (hb.mono fun _ h x hx _ ↦ h x hx) ht
  exact tendsto_nhds_unique (hl.congr fun t ↦ integral_weakLevi_eq (hd t) v η) hr

end LeanGeometry.Kahler
