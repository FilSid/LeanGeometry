module

public import LeanGeometry.Geometry.Kahler.FiberVarianceDerivative
public import LeanGeometry.Geometry.Kahler.RicciDensity
import LeanGeometry.Geometry.Kahler.InverseMetric
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Complex gradients and their energy on a Kähler fiber

The metric dual of the antiholomorphic differential transforms as a
vector under holomorphic chart changes. Its Hermitian norm is a global
energy whose zero set is the locus of complex differentiability.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter IsManifold
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

/-- Real-smooth complex tests are smooth in each chart. -/
theorem smooth_complex_in_chart (u : FunC) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (u ∘ e.val.symm) z := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have he := subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property
  exact contMDiffAt_iff_contDiffAt.mp ((u.contMDiff _).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas he hz))

/-- The coefficient column of the antiholomorphic derivative under a
change between manifold charts. -/
theorem barCoeffs_change (u : FunC) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ q.val.source) :
    let J := LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap
    barCoeffs (u ∘ e.val.symm) z =
      Jᴴ *ᵥ barCoeffs (u ∘ q.val.symm) (q.val (e.val.symm z)) := by
  let P := q.val ∘ e.val.symm
  have h : u ∘ e.val.symm =ᶠ[𝓝 z] (u ∘ q.val.symm) ∘ P := by
    filter_upwards [(e.val.continuousAt_symm hz).eventually
      (q.val.open_source.eventually_mem hx)] with y hy
    simp only [P, Function.comp_apply, q.val.left_inv hy]
  intro J
  have he : barCoeffs (u ∘ e.val.symm) z = barCoeffs ((u ∘ q.val.symm) ∘ P) z := by
    funext i
    rw [barCoeffs, barCoeffs, wirtingerBar, wirtingerBar, h.fderiv_eq (𝕜 := ℝ)]
  exact he.trans (barCoeffs_comp
    ((smooth_complex_in_chart u q (q.val.map_source hx)).differentiableAt (by simp))
    ((chart_change_contDiffAt e q hz hx).differentiableAt (by simp)))

namespace IsPositiveForm

/-- The metric dual of the antiholomorphic differential in a chart. -/
@[expose] noncomputable def chartBarGradient (_hw : IsPositiveForm w) (u : FunC)
    (e : Chart n X) (z : V) : V :=
  (metricMatrix w e z)⁻¹ *ᵥ barCoeffs (u ∘ e.val.symm) z

theorem chartBarGradient_change (hw : IsPositiveForm w) (u : FunC) (e q : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ q.val.source) :
    fderiv ℂ (q.val ∘ e.val.symm) z (hw.chartBarGradient u e z) =
      hw.chartBarGradient u q (q.val (e.val.symm z)) := by
  let J := LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap
  have hJ : IsUnit J.det := by
    have h := (hw.posDef e hz).det_pos.ne'
    rw [metricMatrix_change w e q hz hx, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  have hJ' : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hJ.star
  have he (v : V) : J *ᵥ v = fderiv ℂ (q.val ∘ e.val.symm) z v :=
    LinearMap.toMatrix'_mulVec _ v
  rw [← he, chartBarGradient, chartBarGradient, metricMatrix_change w e q hz hx,
    barCoeffs_change u e q hz hx, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [J.mul_nonsing_inv_cancel_left _ hJ, Jᴴ.nonsing_inv_mul hJ', Matrix.mul_one]

theorem chartBarGradient_smooth (hw : IsPositiveForm w) (u : FunC) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (hw.chartBarGradient u e) z := by
  have hb := barCoeffs_smooth (smooth_complex_in_chart u e hz)
  refine contDiffAt_pi.mpr fun i ↦ ?_
  simp only [chartBarGradient, mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ ↦ (hw.contDiffAt_inverse_metric_entry e hz i j).mul
    (contDiffAt_pi.mp hb j)

/-- The pointwise squared norm of the antiholomorphic derivative. -/
@[expose] noncomputable def barEnergy (hw : IsPositiveForm w) (u : FunC) (x : X) : ℝ :=
  let e := achart V x
  (star (barCoeffs (u ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient u e (e.val x)).re

theorem barEnergy_apply (hw : IsPositiveForm w) (u : FunC) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.barEnergy u (e.val.symm z) =
      (star (barCoeffs (u ∘ e.val.symm) z) ⬝ᵥ hw.chartBarGradient u e z).re := by
  let q := achart V (e.val.symm z)
  have hx : e.val.symm z ∈ q.val.source := mem_chart_source _ _
  have h := hw.chartBarGradient_change u e q hz hx
  let J := LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap
  have he (v : V) : J *ᵥ v = fderiv ℂ (q.val ∘ e.val.symm) z v :=
    LinearMap.toMatrix'_mulVec _ v
  rw [barCoeffs_change u e q hz hx, star_mulVec, conjTranspose_conjTranspose,
    ← dotProduct_mulVec, he, h]
  rfl

omit [IsManifold 𝓘(ℂ, V) ω X] in
theorem barEnergy_nonneg (hw : IsPositiveForm w) (u : FunC) (x : X) :
    0 ≤ hw.barEnergy u x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hp := (hw.posDef e (e.val.map_source hx)).inv.posSemidef
  exact (Complex.nonneg_iff.mp
    (hp.dotProduct_mulVec_nonneg (barCoeffs (u ∘ e.val.symm) (e.val x)))).1

theorem barEnergy_continuous (hw : IsPositiveForm w) (u : FunC) :
    Continuous (hw.barEnergy u) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hb := (barCoeffs_smooth (smooth_complex_in_chart u e hz)).continuousAt
  have hg := (hw.chartBarGradient_smooth u e hz).continuousAt
  have hc : Continuous (fun p : V × V ↦ (star p.1 ⬝ᵥ p.2).re) :=
    Complex.continuous_re.comp (continuous_fst.star.dotProduct continuous_snd)
  apply ((hc.continuousAt.comp (hb.prodMk hg)).comp (e.val.continuousAt hx)).congr
  filter_upwards [e.val.open_source.mem_nhds hx] with y hy
  exact (hw.barEnergy_apply u e (e.val.map_source hy)).symm.trans
    (congrArg (hw.barEnergy u) (e.val.left_inv hy))

theorem barEnergy_eq_zero_iff (hw : IsPositiveForm w) (u : FunC) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.barEnergy u (e.val.symm z) = 0 ↔ DifferentiableAt ℂ (u ∘ e.val.symm) z := by
  rw [← barCoeffs_eq_zero_iff ((smooth_complex_in_chart u e hz).differentiableAt (by simp)),
    hw.barEnergy_apply u e hz, chartBarGradient]
  constructor
  · intro h
    by_contra hn
    exact (Complex.pos_iff.mp ((hw.posDef e hz).inv.dotProduct_mulVec_pos hn)).1.ne' h
  intro h
  rw [h, star_zero, zero_dotProduct, Complex.zero_re]

/-- On a compact connected complex manifold a zero-energy test is constant. -/
theorem exists_eq_const_of_barEnergy_eq_zero [CompactSpace X] [PreconnectedSpace X]
    (hw : IsPositiveForm w) (u : FunC) (h : ∀ x, hw.barEnergy u x = 0) :
    ∃ c : ℂ, ∀ x, u x = c := by
  have hd : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u := by
    intro x
    rw [mdifferentiableAt_iff, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ]
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    exact ⟨u.contMDiff.continuous.continuousAt,
      (hw.barEnergy_eq_zero_iff u e (e.val.map_source hx)).mp (h _)⟩
  obtain ⟨c, hc⟩ := hd.exists_eq_const_of_compactSpace
  exact ⟨c, fun x ↦ congrFun hc x⟩

end IsPositiveForm
end LeanGeometry.Kahler
