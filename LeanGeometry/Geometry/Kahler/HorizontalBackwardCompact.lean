module

public import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Compactness of isometries with convergent base points

A sequence of chart differentials preserving a fixed positive form has
a subsequence converging to an injection when the target points converge
in a chart. Normalization by the operator norm rules out escape to infinity.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Metric
open scoped Topology ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "T" => (V →L[ℝ] V)
local notation "B" => (V [⋀^Fin 2]→L[ℝ] ℝ)

private theorem tendsto_metric_pairing (e : Chart n X) {y : V} (hy : y ∈ e.val.target)
    {x : ℕ → V} (hx : Tendsto x atTop (𝓝 y)) {J : ℕ → T} {K : T}
    (hJ : Tendsto J atTop (𝓝 K)) (v : V) :
    Tendsto (fun j ↦ w.val e (x j) ![J j v, Complex.I • J j v]) atTop
      (𝓝 (w.val e y ![K v, Complex.I • K v])) := by
  have h : Continuous (fun p : B × T ↦ p.1 ![p.2 v, Complex.I • p.2 v]) := by
    have hv : Continuous (fun p : B × T ↦ p.2 v) := continuous_snd.clm_apply continuous_const
    apply Continuous.eval continuous_fst
    apply Continuous.matrixVecCons hv
    exact Continuous.matrixVecCons ((continuous_const (y := Complex.I)).smul hv) continuous_const
  exact h.continuousAt.tendsto.comp
    ((((w.property.2.1 e y hy).1.continuousAt).tendsto.comp hx).prodMk_nhds hJ)

private theorem pairing_scale (b : B) (v : V) (t : ℝ) :
    b ![t • v, Complex.I • t • v] = t * (t * b ![v, Complex.I • v]) := by
  rw [smul_comm Complex.I t]
  change b.curryLeft (t • v) ![t • (Complex.I • v)] = _
  rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change t * (b.curryLeft v).curryLeft (t • (Complex.I • v)) ![] = _
  rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

/-- A subsequential limit of the normalized differentials exists and
is injective. No choice of local orthonormal frames is needed. -/
theorem IsPositiveForm.exists_tendsto_isometry (hw : IsPositiveForm w)
    (e q : Chart n X) {z y : V} (hz : z ∈ e.val.target) (hy : y ∈ q.val.target)
    {x : ℕ → V} (hx : Tendsto x atTop (𝓝 y)) (J : ℕ → T)
    (hJ : ∀ j v, w.val q (x j) ![J j v, Complex.I • J j v] =
      w.val e z ![v, Complex.I • v]) :
    ∃ (φ : ℕ → ℕ) (K : T), StrictMono φ ∧ Function.Injective K ∧
      ∀ v, Tendsto (fun j ↦ J (φ j) v) atTop (𝓝 (K v)) := by
  by_cases h : ∃ C : ℝ, ∃ᶠ j in atTop, J j ∈ closedBall (0 : T) C
  · obtain ⟨C, hC⟩ := h
    obtain ⟨K, _, φ, hφ, hk⟩ :=
      tendsto_subseq_of_frequently_bounded isBounded_closedBall hC
    refine ⟨φ, K, hφ, ?_, fun v ↦ ?_⟩
    · apply (injective_iff_map_eq_zero K).mpr
      intro v hv
      have ht := tendsto_metric_pairing (w := w) q hy (hx.comp hφ.tendsto_atTop) hk v
      have he : w.val e z ![v, Complex.I • v] = 0 := by
        simp only [Function.comp_apply, hJ, hv, smul_zero] at ht
        have h0 : w.val q y ![(0 : V), 0] = 0 := by
          change (w.val q y).curryLeft 0 ![0] = _
          rw [map_zero]
          rfl
        exact (tendsto_nhds_unique tendsto_const_nhds ht).trans h0
      by_contra hn
      exact (hw e z hz v hn).ne' he
    · exact (show Continuous (fun L : T ↦ L v) from
        continuous_id.clm_apply continuous_const).continuousAt.tendsto.comp hk
  have hnorm : Tendsto (fun j ↦ ‖J j‖) atTop atTop := by
    refine tendsto_atTop.2 fun C ↦ ?_
    have hC := not_frequently.mp (not_exists.mp h C)
    filter_upwards [hC] with j hj
    exact le_of_not_ge (fun h ↦ hj (mem_closedBall_zero_iff.mpr h))
  let A (j : ℕ) := ‖J j‖⁻¹ • J j
  have hA : ∀ᶠ j in atTop, ‖A j‖ = 1 := by
    filter_upwards [hnorm.eventually (eventually_gt_atTop 0)] with j hj
    exact norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp hj.ne')
  obtain ⟨K, _, φ, hφ, hk⟩ := tendsto_subseq_of_frequently_bounded
    (s := closedBall (0 : T) 1) isBounded_closedBall (x := A)
    (hA.frequently.mono fun j hj ↦ mem_closedBall_zero_iff.mpr hj.le)
  have h1 : ‖K‖ = 1 := tendsto_nhds_unique hk.norm
    (tendsto_const_nhds.congr' ((hφ.tendsto_atTop.eventually hA).mono fun _ h ↦ h.symm))
  have h0 : K = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have ht := tendsto_metric_pairing (w := w) q hy (hx.comp hφ.tendsto_atTop) hk v
    have hi := (tendsto_inv_atTop_zero.comp hnorm).comp hφ.tendsto_atTop
    have hzero := hi.mul (hi.mul (tendsto_const_nhds (x := w.val e z ![v, Complex.I • v])))
    simp only [Function.comp_apply, A, _root_.smul_apply, pairing_scale, hJ] at ht
    simp only [Function.comp_def, zero_mul] at hzero
    by_contra hn
    exact (hw q y hy (K v) hn).ne' (tendsto_nhds_unique ht hzero)
  exact False.elim (one_ne_zero (h1.symm.trans (by rw [h0, norm_zero])))

end LeanGeometry.Kahler
