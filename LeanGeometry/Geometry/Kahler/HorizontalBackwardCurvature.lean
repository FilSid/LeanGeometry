module

public import LeanGeometry.Geometry.Kahler.HorizontalParallelCurvature
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Curvature transport in holomorphic coordinates

A holomorphic matrix-valued isometry covering a holomorphic map transports
the real curvature. The base differential enters only in the first two
arguments. This permits the fiber isometry to undo a dilation.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private noncomputable def realAction : M →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B ↦ LinearMap.toContinuousLinearMap
      ((T).toLinearEquiv.conj (B.mulVecLin.restrictScalars ℝ))
    map_add' := fun A B ↦ by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change T ((A + B) *ᵥ S v) = T (A *ᵥ S v) + T (B *ᵥ S v)
      rw [add_mulVec, map_add]
    map_smul' := fun r A ↦ by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change T ((r • A) *ᵥ S v) = r • T (A *ᵥ S v)
      rw [smul_mulVec, map_smul] }

private theorem derivative_real_chart {F : V → V} {x : E} (hd : DifferentiableAt ℂ F (S x))
    (u : E) : fderiv ℝ ((T) ∘ F ∘ S) x u = T (fderiv ℂ F (S x) (S u)) := by
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    hd.fderiv_restrictScalars ℝ]
  rfl

/-- Curvature transport in a pair of holomorphic charts only requires
a germ of isometries near the evaluation point. -/
theorem IsPositiveForm.chartRealCurvature_intertwine_of_holomorphic (hw : IsPositiveForm w)
    (e q : Chart n X) {F : V → V} {A : V → M} {z : V} (hz : z ∈ e.val.target)
    (hq : F z ∈ q.val.target)
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ A x ∧ DifferentiableAt ℂ F x ∧
      ∀ v, w.val q (F x) ![A x *ᵥ v, I • (A x *ᵥ v)] = w.val e x ![v, I • v])
    (u v p : V) :
    T (A z *ᵥ S (chartRealCurvature w e (T z) (T u) (T v) (T p))) =
      chartRealCurvature w q (T (F z)) (T (fderiv ℂ F z u)) (T (fderiv ℂ F z v)) (T (A z *ᵥ p)) := by
  let G := (T) ∘ F ∘ S
  let K := realAction (n := n) ∘ A ∘ S
  have he : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hq' : S (G (T z)) ∈ q.val.target := by
    simpa only [G, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hq
  have h' : ∀ᶠ x in 𝓝 (T z), DifferentiableAt ℂ A (S x) ∧ DifferentiableAt ℂ F (S x) ∧
      ∀ v, w.val q (F (S x)) ![A (S x) *ᵥ v, I • (A (S x) *ᵥ v)] = w.val e (S x) ![v, I • v] :=
    ((S).continuous.tendsto _).eventually (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp h
  have hF : ContDiffAt ℂ 2 F (S (T z)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have hd : DifferentiableOn ℂ F U := fun _ hx ↦ (hU hx).2.1.differentiableWithinAt
    exact (hd.contDiffOn_of_finiteDimensional ho).contDiffAt (ho.mem_nhds hzU)
  have hA : ContDiffAt ℂ 2 A (S (T z)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have hd : DifferentiableOn ℂ A U := fun _ hx ↦ (hU hx).1.differentiableWithinAt
    exact (hd.contDiffOn_of_finiteDimensional ho).contDiffAt (ho.mem_nhds hzU)
  have hG : ContDiffAt ℝ 2 G (T z) := (T).contDiff.contDiffAt.comp _
    ((hF.restrict_scalars ℝ).comp _ (S).contDiff.contDiffAt)
  have hK : ContDiffAt ℝ 2 K (T z) := (realAction (n := n)).contDiff.contDiffAt.comp _
    ((hA.restrict_scalars ℝ).comp _ (S).contDiff.contDiffAt)
  have hr : ∀ᶠ x in 𝓝 (T z), ∀ a, fderiv ℝ G x (I • a) = I • fderiv ℝ G x a ∧
      K x (I • a) = I • K x a ∧ ∀ b, fderiv ℝ K x (I • a) b = I • fderiv ℝ K x a b := by
    filter_upwards [h'] with x hx
    intro a
    refine ⟨?_,?_,?_⟩
    · unfold G
      rw [derivative_real_chart hx.2.1, derivative_real_chart hx.2.1,
        show S (I • a) = I • S a from rfl, map_smul]
      rfl
    · change T (A (S x) *ᵥ S (I • a)) = I • T (A (S x) *ᵥ S a)
      rw [show S (I • a) = I • S a from rfl, mulVec_smul]
      rfl
    · intro b
      have hd := ((hx.1.restrictScalars ℝ).comp x (S).differentiableAt).hasFDerivAt
      unfold K
      rw [((realAction (n := n)).hasFDerivAt.comp x hd).fderiv, ContinuousLinearEquiv.comp_right_fderiv,
        hx.1.fderiv_restrictScalars ℝ]
      change T (fderiv ℂ A (S x) (S (I • a)) *ᵥ S b) = I • T (fderiv ℂ A (S x) (S a) *ᵥ S b)
      rw [show S (I • a) = I • S a from rfl, map_smul, smul_mulVec]
      rfl
  have hm : ∀ᶠ x in 𝓝 (T z), ∀ a,
      chartRealMetric w q (G x) (K x a) (K x a) = chartRealMetric w e x a a := by
    filter_upwards [h'] with x hx
    intro a
    change chartRealMetric w q (T (F (S x))) (T (A (S x) *ᵥ S a)) (T (A (S x) *ᵥ S a)) = _
    simp only [chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact hx.2.2 (S a)
  have hc := hw.chartRealCurvature_intertwine e q G K he hq' hG hK hr hm (T u) (T v) (T p)
  unfold G K at hc
  rw [derivative_real_chart h'.self_of_nhds.2.1, derivative_real_chart h'.self_of_nhds.2.1] at hc
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at hc
  exact hc

end LeanGeometry.Kahler
