module

public import LeanGeometry.Bridges.Kahler.PrimitiveWeakLevi
public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
public import LeanGeometry.Geometry.Complex.RealModel
import LeanGeometry.Bridges.Kahler.LeviCoordinates
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Tactic.Linarith

/-! # Slicing the weak limit along a holomorphic map

A fiber need not carry positive ambient measure. Pull the smooth
primitives back before taking the limit, so that the actual pointwise
matrix defines the weak Levi tests on each individual slice.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory TopologicalSpace Set KAWA Real Matrix
open scoped Distributions Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "W" => (Fin m → ℂ)
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "q" => euclideanModelEquiv m

/-- Continuity of the initial metric evaluated along a holomorphic slice. -/
theorem continuousAt_slice_pairing (w : ↥(closedForms n X)) (e : Chart n X)
    {P : W → V} {x : W} (he : P x ∈ e.val.target) (hP : ContDiffAt ℂ 2 P x) (v : W) :
    ContinuousAt (fun z ↦ let u := fderiv ℂ P z v
      w.val e (P z) ![u,Complex.I • u]) x := by
  have hc : ContinuousAt (fun z ↦ fderiv ℂ P z v) x :=
    (hP.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hM : ContinuousAt (fun z ↦ metricMatrix w e (P z)) x :=
    (metricMatrix_smooth w e he).continuousAt.comp hP.continuousAt
  have hl : ContinuousAt (fun z ↦ 2 * (star (fderiv ℂ P z v) ⬝ᵥ
      (metricMatrix w e (P z) *ᵥ fderiv ℂ P z v)).re) x := by fun_prop
  refine hl.congr ?_
  filter_upwards [hP.continuousAt.eventually (e.val.open_target.eventually_mem he)] with z hz
  rw [metricMatrix_eval w e hz,mulVec_smul,dotProduct_smul,smul_eq_mul,Complex.I_mul_im]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The locally integrable weak Levi coefficient on a holomorphic slice
is the restriction of the pointwise limiting matrix paired with the
complex derivative of the slice. -/
theorem weakLevi_limit_comp_holomorphic (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop) (e : Chart n X)
    (hd : ∀ (s : ℝ) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hm : ∀ z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (D : Opens E) (P : W → V) (hP : ∀ y ∈ D,
      P ((euclideanModelEquiv m).symm y) ∈ e.val.target ∧
        ContDiffAt ℂ 2 P ((euclideanModelEquiv m).symm y)) (v : W) :
    let A z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    let L (y : E) := let x := (euclideanModelEquiv m).symm y
      let u := fderiv ℂ P x v
      2 * (star u ⬝ᵥ (A (P x) *ᵥ u)).re
    LocallyIntegrableOn L D volume ∧ ∀ η : 𝓓(D, ℝ),
      (∫ y, weakLevi η (q v) y * g (e.val.symm (P ((euclideanModelEquiv m).symm y)))) =
        ∫ y, η y * L y := by
  intro A L
  let Q := (euclideanModelEquiv m).symm
  let R := e.val.symm ∘ P ∘ Q
  let B := fun s ↦ U s ∘ R
  let d := fun y ↦ fderiv ℂ P (Q y) v
  let M := fun y ↦ w.val e (P (Q y)) ![d y,Complex.I • d y]
  let H := fun (s : ℝ) y ↦ exp (-2 * a * s) *
    pullbackPairing w (Φ s) e (P (Q y)) (d y) (Complex.I • d y)
  have hM : ContinuousOn M D := by
    intro y hy
    exact ((continuousAt_slice_pairing w e (hP y hy).1 (hP y hy).2 v).comp
      Q.continuous.continuousAt).continuousWithinAt
  have hB (s : ℝ) : ContDiffOn ℝ 2 (B s) D := by
    intro y hy
    exact (((hd s _ (hP y hy).1).1.comp (Q y) ((hP y hy).2.restrict_scalars ℝ)).comp
      y Q.contDiff.contDiffAt).contDiffWithinAt
  have he (s : ℝ) (y : E) (hy : y ∈ D) :
      weakLevi (B s) (q v) y = H s y - exp (-2 * a * s) * M y := by
    obtain ⟨h,h'⟩ := hd s _ (hP y hy).1
    have hL := weakLevi_coordinates (h.comp (Q y) ((hP y hy).2.restrict_scalars ℝ)) v
    have ht := extDeriv_dC_comp_complex h (hP y hy).2 v (Complex.I • v)
    rw [map_smul] at ht
    rw [show q (Q y) = y from (euclideanModelEquiv m).apply_symm_apply y] at hL
    exact (hL.trans ht).trans (eq_sub_of_add_eq' (h' (d y) (Complex.I • d y)).symm)
  have hp : TendstoLocallyUniformlyOn B (g ∘ R) atTop D :=
    (hU.tendstoLocallyUniformlyOn (s := univ)).comp R (mapsTo_univ _ _)
      (e.val.continuousOn_symm.comp
        (fun y hy ↦ ((hP y hy).2.continuousAt.comp Q.continuous.continuousAt).continuousWithinAt)
        (fun y hy ↦ (hP y hy).1))
  refine integral_weakLevi_mul_eq_of_tendsto _ hB hp hM ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    intro y hy
    have h0 : H 0 y = M y := by
      simp only [H, M, mul_zero, exp_zero, one_mul]
      exact pullbackPairing_zero w Φ e (hP y hy).1 _ _
    have h := hm _ (hP y hy).1 (d y)
    have hn : 0 ≤ M y := h0 ▸ h.2 0
    have h1 : H t y ≤ M y := (h.1 ht).trans h0.le
    have h2 : exp (-2 * a * t) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le) ht)
    have h3 : exp (-2 * a * t) * M y ≤ M y := mul_le_of_le_one_left hn h2
    have h4 : 0 ≤ H t y := h.2 t
    rw [he t y hy, abs_le]
    exact ⟨by linarith, (sub_le_self _ (mul_nonneg (exp_pos _).le hn)).trans h1⟩
  intro y hy
  have hexp : Tendsto (fun t : ℝ ↦ exp (-2 * a * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two ha) tendsto_id)
  have h := (tendsto_rescaledMetricMatrix w Φ a e (hP y hy).1 (hm _ (hP y hy).1)).2.2.2.2.1
    (d y) (Complex.I • d y)
  rw [mulVec_smul,dotProduct_smul,smul_eq_mul,Complex.I_mul_im] at h
  have hl := h.sub (hexp.mul_const (M y))
  rw [zero_mul, sub_zero] at hl
  exact hl.congr fun t ↦ (he t y hy).symm

end LeanGeometry.Kahler
