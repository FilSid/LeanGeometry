module

public import LeanGeometry.Bridges.Kahler.HorizontalBackwardFlat
public import LeanGeometry.Bridges.Kahler.HorizontalBackwardGlobal
import LeanGeometry.Geometry.Kahler.HorizontalBackwardRotation
import LeanGeometry.Geometry.Kahler.HorizontalParallelBasis

/-! # A global parallel frame for the limit projection

Extend a unitary basis at one point by the covering of horizontal
parallel germs. Constancy of the intrinsic pairing and parallelism of
the complex structure preserve the full unitary frame at every point.
Simple connectivity is used for the global extension step.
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

/-- In a simply connected shrinker the horizontal image has a global
orthonormal parallel frame, indexed by its complex dimension. -/
theorem IsKahlerRicciShrinker.exists_parallel_frame_of_limit [SimplyConnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (G p : FunR) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    ∃ W : Fin d → X → E, (∀ i x, IsParallelAt w (W i) x) ∧
      ∀ (e : Chart n X) x, x ∈ e.val.source →
        let z := e.val x
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let U := fun i ↦ chartRealField (W i) e (T z)
        let g := chartRealMetric w e (T z)
        (∀ i, P *ᵥ S (U i) = S (U i)) ∧
        (∀ i j, g (U i) (U j) = if i = j then 1 else 0) ∧
        (∀ i j, g (U i) (I • U j) = 0) ∧
        ∀ v : E, P *ᵥ S v = S v →
          v = ∑ i, (g v (U i) • U i + g v (I • U i) • (I • U i)) := by
  let x₀ : X := Classical.choice inferInstance
  let q := achart V x₀
  have hq : x₀ ∈ q.val.source := mem_chart_source _ _
  have hz := q.val.map_source hq
  obtain ⟨h₁,h₂,_⟩ := hP q _ hz
  obtain ⟨B,hB,hg,hJ⟩ := hs.positive.exists_orthonormal_of_projection q hz _ h₁ h₂
  have hl := hs.positive.exists_parallel_of_flat_projection (ddC n X p) (d := d)
    (fun e z h ↦ ⟨(hP e z h).1,(hP e z h).2.1⟩)
    (fun e _ h ↦ hs.wirtingerBar_projection_eq_zero_of_limit G p hp hG hP e h)
    (fun e _ h ↦ hs.chartRealCurvature_projection_eq_zero_of_limit G p hp hG hP e h) x₀
  choose W hW hpar using fun i ↦ hl (B i) (hB i)
  have h₀ (i) : chartRealField (W i) q (T (q.val x₀)) = B i := by
    rw [chartRealField_apply _ q hq, chartRealTransition_self q hq, hW]
  have hh (i) (x) : IsParallelAt w (W i) x := (hpar i x).2
  refine ⟨W,hh,?_⟩
  intro e x hx z P U g
  have hx' : S (T z) ∈ e.val.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source hx
  have hz' : S (T (q.val x₀)) ∈ q.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hi (i) : P *ᵥ S (U i) = S (U i) := by
    have he := hs.positive.chartRealTransition_raised (ddC n X p) (achart V x) e
      (mem_chart_source _ _) hx (W i x)
    dsimp only at he
    rw [(hpar i x).1, ContinuousLinearEquiv.apply_symm_apply] at he
    apply (T).injective
    unfold U z
    rw [chartRealField_apply _ e hx, ContinuousLinearEquiv.apply_symm_apply]
    exact he
  have hu (i j) : g (U i) (U j) = if i = j then 1 else 0 := by
    have h := hs.positive.chartRealMetric_eq_of_parallelAt (hh i) (hh j) e q hx hq
    rw [h₀,h₀,hg] at h
    exact h
  have hj (i j) : g (U i) (I • U j) = 0 := by
    have h := hs.positive.chartRealMetric_eq_of_parallelAt (hh i)
      (fun y ↦ (hh j y).rotate hs.positive) e q hx hq
    rw [chartRealField_rotate _ e hx', chartRealField_rotate _ q hz', h₀, h₀, hJ] at h
    exact h
  obtain ⟨hP₁,hP₂,_⟩ := hP e _ (e.val.map_source hx)
  exact ⟨hi, hu, hj, hs.positive.eq_sum_of_orthonormal_projection e (e.val.map_source hx)
    P hP₁ hP₂ U hi hu hj⟩

end LeanGeometry.Kahler
