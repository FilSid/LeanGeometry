module

public import LeanGeometry.Bridges.Kahler.HorizontalBackwardFrame
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardSubmersion
import LeanGeometry.Geometry.Kahler.HorizontalBackwardPrimitive
import LeanGeometry.Geometry.Kahler.HorizontalBackwardChart
import LeanGeometry.Geometry.Kahler.HorizontalParallelPotential

/-! # Global holomorphic coordinates of the horizontal projection

Pair the normalized gradient with each parallel unit vector and its
rotation. These real and imaginary parts have parallel gradients and
give holomorphic coordinates with unit differential on the horizontal
frame. Their squared norm recovers the original limit potential.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The same normalized smooth limit gives a holomorphic submersion,
unit parallel gradients and the exact norm identity for the scale a. -/
theorem IsKahlerRicciShrinker.exists_holomorphic_coordinates_of_limit [SimplyConnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    ∃ (s r : Fin d → FunR) (Z : X → (Fin d → ℂ)),
      (∀ x i, Z x i = (s i x : ℂ) + Complex.I * (r i x : ℂ)) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z) ∧
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        hs.positive.chartGradient (r i) e z = Complex.I • hs.positive.chartGradient (s i) e z) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0) ∧
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient (s i) e z) = Pi.single i 1) ∧
      ∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2 := by
  obtain ⟨W,hW,hframe⟩ := hs.exists_parallel_frame_of_limit G p hp hG hP
  let R := fun i x ↦ I • W i x
  have hR (i x) : IsParallelAt w (R i) x := (hW i x).rotate hs.positive
  have he (e : Chart n X) (x : X) (hx : x ∈ e.val.source) :
      S (T (e.val x)) ∈ e.val.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source hx
  have hH (e : Chart n X) (x : X) (hx : x ∈ e.val.source) (v : E) :
      let P := (metricMatrix w e (e.val x))⁻¹ * metricMatrix (ddC n X p) e (e.val x)
      chartRealCovDeriv w e (hs.positive.chartRealGradient p e) (T (e.val x)) v =
        T (P *ᵥ S v) := by
    have h := hs.chartRealCovDeriv_eq_projection_of_limit G p hp hG hP e (he e x hx) v
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  have hs' (i) := hs.positive.exists_parallel_primitive p (W i) (hW i) (by
    intro e x hx
    dsimp only
    rw [hH e x hx, (hframe e x hx).1, ContinuousLinearEquiv.apply_symm_apply])
  have hr' (i) := hs.positive.exists_parallel_primitive p (R i) (hR i) (by
    intro e x hx
    dsimp only [R]
    have hI (v : E) : S (I • v) = I • S v := rfl
    rw [hH e x hx, chartRealField_rotate _ e (he e x hx), hI, mulVec_smul, (hframe e x hx).1,
      ← hI, ContinuousLinearEquiv.apply_symm_apply])
  choose s hS hDs using hs'
  choose r hQ hDr using hr'
  have hR' (i) (e : Chart n X) x (hx : x ∈ e.val.source) :
      chartRealField (R i) e (T (e.val x)) = I • chartRealField (W i) e (T (e.val x)) :=
    chartRealField_rotate _ e (he e x hx)
  have hrot (i) (e : Chart n X) z (hz : z ∈ e.val.target) :
      hs.positive.chartGradient (r i) e z = I • hs.positive.chartGradient (s i) e z := by
    have hx := e.val.map_target hz
    have h := (hQ i e _ hx).2.trans ((hR' i e _ hx).trans
      (congrArg (I • ·) (hS i e _ hx).2.symm))
    simp only [IsPositiveForm.chartRealGradient, Function.comp_apply, e.val.right_inv hz,
      ContinuousLinearEquiv.symm_apply_apply] at h
    exact (T).injective h
  have hss (i j x) : hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0 := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    rw [hs.positive.gradientPair_eq_chartRealMetric _ _ e hx, (hS i e x hx).2, (hS j e x hx).2]
    exact (hframe e x hx).2.1 i j
  have hrr (i j x) : hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0 := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    rw [hs.positive.gradientPair_eq_chartRealMetric _ _ e hx, (hQ i e x hx).2, (hQ j e x hx).2,
      hR' i e x hx, hR' j e x hx, chartRealMetric_rotate _ e (he e x hx)]
    exact (hframe e x hx).2.1 i j
  have hsr (i j x) : hs.positive.gradientPair (s i) (r j) x = 0 := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    rw [hs.positive.gradientPair_eq_chartRealMetric _ _ e hx, (hS i e x hx).2, (hQ j e x hx).2,
      hR' j e x hx]
    exact (hframe e x hx).2.2.1 i j
  let Z := fun x i ↦ (s i x : ℂ) + I * (r i x : ℂ)
  obtain ⟨ha,hd⟩ := hs.positive.holomorphic_of_rotated_gradients s r hrot hss hsr
  refine ⟨s,r,Z,fun _ _ ↦ rfl,ha,hrot,hDs,hDr,hss,hrr,hsr,hd,?_⟩
  intro x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hsq := hs.positive.gradientSq_of_scaled_limit G p hs.scale_pos hp hG
  have h := hs.positive.potential_eq_sum_norm_sq_of_frame p hsq e (he e x hx)
    (fun i ↦ chartRealField (W i) e (T (e.val x))) (by
      intro v hv
      rw [hH e x hx] at hv
      apply (hframe e x hx).2.2.2 v
      exact (T).injective (hv.trans ((T).apply_symm_apply _).symm))
    (fun i ↦ s i x) (fun i ↦ r i x) (fun i ↦ (hS i e x hx).1)
    (fun i ↦ by rw [← hR' i e x hx]; exact (hQ i e x hx).1)
  rw [ContinuousLinearEquiv.symm_apply_apply, e.val.left_inv hx] at h
  change 2 * G x = a * ∑ i, ‖(s i x : ℂ) + I * (r i x : ℂ)‖ ^ 2
  rw [← h, hp, mul_left_comm, mul_div_cancel₀ _ hs.scale_pos.ne']

end LeanGeometry.Kahler
