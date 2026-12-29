module

public import LeanGeometry.Bridges.Kahler.HorizontalBackwardDerivative
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardCurvature
import LeanGeometry.Geometry.Kahler.HorizontalBackwardCurvatureLimit
import LeanGeometry.Geometry.Kahler.HorizontalBackwardIsometry

/-! # Flatness of the horizontal bundle of the smooth limit

The normalized derivative of the backward gradient flow is a holomorphic
fiber isometry. It transports the curvature without a scaling factor on
the output, while the base differential contracts horizontal directions.
This proves vanishing of the original curvature on horizontal vectors.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The curvature annihilates the image of the limit projection in
every chart of the original shrinker. -/
theorem IsKahlerRicciShrinker.chartRealCurvature_projection_eq_zero_of_limit
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u v b : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
    chartRealCurvature w e y u v (T (P *ᵥ S b)) = 0 := by
  intro P
  let z := S y
  obtain ⟨_, Ψ, _, hγ, hscl, hb, hd⟩ := hs.exists_gradient_flow_of_limit G p hp hG hP
  obtain ⟨x,hx,_⟩ := hb (e.val.symm z)
  let q := achart V x
  have hq : x ∈ q.val.source := mem_chart_source _ _
  obtain ⟨c,hc⟩ := eventually_atBot.mp (hx.eventually (q.val.open_source.eventually_mem hq))
  let τ := fun j : ℕ ↦ min c (-(j : ℝ))
  have ht : Tendsto τ atTop atBot := by
    refine tendsto_atBot.2 fun a ↦ ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-a))] with j hj
    exact min_le_of_right_le (neg_le.mp hj)
  have hq' (j : ℕ) : Ψ (τ j) (e.val.symm z) ∈ q.val.source := hc _ (min_le_left _ _)
  let F := fun j ↦ q.val ∘ Ψ (τ j) ∘ e.val.symm
  have hF : Tendsto (fun j ↦ F j z) atTop (𝓝 (q.val x)) :=
    (q.val.continuousAt hq).tendsto.comp (hx.comp ht)
  choose A hA hD using fun j ↦ hs.positive.exists_holomorphic_isometry_of_homogeneous
    p Ψ hγ hscl hd (τ j) e q hy (hq' j) (fun s h ↦ (hP e s h).1)
    (fun _ h ↦ hs.wirtingerBar_projection_eq_zero_of_limit G p hp hG hP e h)
  let J := fun j ↦ ((A j z).mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  have hi (j : ℕ) (a : V) : w.val q (F j z) ![J j a, Complex.I • J j a] =
      w.val e z ![a, Complex.I • a] := (hA j).self_of_nhds.2.2 a
  have h := hs.positive.chartRealCurvature_eq_zero_of_contraction e q hy (q.val.map_source hq)
    hF P (hP e z hy).1 (Real.tendsto_exp_atBot.comp ht) J (fun j ↦ fderiv ℂ (F j) z)
    hi hD (fun j ↦ hs.positive.chartRealCurvature_intertwine_of_holomorphic e q hy
      (q.val.map_source (hq' j)) (hA j)) u v b
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

end LeanGeometry.Kahler
